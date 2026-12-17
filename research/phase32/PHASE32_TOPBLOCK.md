# Phase 32 (S2) — Top Block at the Moving Split $X/4$ (base 4)

**Status of every $D$-sum below: [COMPUTED truncated].**  
**Verdict: TopBlockHyp PLAUSIBLE [COMPUTED truncated]** — with the mandatory
bias qualification in §6: the missing-$q>Q$ fluctuation scale exceeds the
truncated top ratio for all three $k$, so truncated $D$-data alone cannot
confirm the true (untruncated) statement; plausibility rests jointly on
truncated smallness *and* the $\mu$-model census decline (§5).

Deliverables:

- `research/phase32/computational/phase32_topblock.py`
- `research/phase32/computational/phase32_topblock.json`
- `research/phase32/PHASE32_TOPBLOCK.md` (this file)

Run: `python research/phase32/computational/phase32_topblock.py`
(XMAX $=10^6$, QMAX $=10^7$; runtime 218.2 s; exit 0; 0 inconsistencies).
No Lean files were touched by S2.

---

## 1. Definitions and method

Base $a=4$, $k\in\{36,18,10\}$.  $P_k$ = odd primes $p\nmid k$ with
$\operatorname{ord}_p(k)=\operatorname{ord}_p(4)=:d_p$, $a_p\in[0,d_p)$ the
unique exponent with $4^{a_p}\equiv k\pmod p$.  Exactly as in Phase 29/31:

$$\nu_p^Q=\#\{\text{prime }q\in(p,Q]:q\nmid d_p,\ q\mid 4^p-k,\ q\equiv a_p\pmod{d_p}\},$$
$$\omega_p^Q=\#\{\text{prime }q\in(p,Q]:q\nmid d_p,\ q\mid 4^p-k\},\quad
\operatorname{main}_p^Q=\omega_p^Q/\varphi(d_p),\quad D_p^Q=\nu_p^Q-\operatorname{main}_p^Q
\quad\text{[COMPUTED truncated].}$$

Moving split at $X/4$, implemented **directly per checkpoint** (not via
dyadic blocks, whose partial block at $X/4$ would be misclassified):

$$\operatorname{top}(X)=\{p\in P_k:p\le X,\ 4d_p>X\},\qquad
\operatorname{small}(X)=\{p\in P_k:p\le X,\ 4d_p\le X\},$$
$$\operatorname{TopSum}_Q=\sum_{p\in\operatorname{top}(X)}D_p^Q,\quad
\operatorname{SmallSum}_Q=\sum_{p\in\operatorname{small}(X)}D_p^Q
\quad\text{[COMPUTED truncated].}$$

Checkpoints $X\in\{1000,10000,50000,100000,200000,500000,10^6\}$; $Q$ staged
over $\{10^5,10^6,10^7\}$ crossed with $X$, plus the staged diagonal
$Q_X=\min(10X,10^7)$ (7 distinct thresholds, 49 grid rows per $k$).
Core sieve/admissible code adapted from
`research/phase31/computational/phase31_dyadic.py` (fused DLP marking +
AP sweep to $QMAX=10^7$); aggregation, split logic, $t_p$/$\mu$ census and
verdict are new.

**Structural equivalence (verified exhaustively in-run).** Since $4$ is a
square mod $p$ ($p$ odd), $4^{(p-1)/2}\equiv1$, so $d_p\mid(p-1)/2$ for every
admissible $p$ (0 failures in-run). With $t_p=\frac{(p-1)/2}{d_p}\ge1$:

$$d_p>X/4\ \Longleftrightarrow\ t_p=1\ \text{and}\ p>X/2+1,$$

because $t_p\ge2\Rightarrow d_p\le(p-1)/4<X/4$ for $p\le X$, while $t_p=1$
gives $d_p=(p-1)/2$. In-run check over all admissible $p$ at all 7
checkpoints: **0 mismatches**. So top$(X)$ is exactly the $t_p=1$ admissible
primes in $(X/2,X]$ — a large share of the *count* (35–41% at $10^6$) carrying
a tiny share of the *main mass* ($\varphi(d_p)$ is huge there).

**Auxiliary $\mu$-model census** [COMPUTED mu-model census, *not* truncated
$D$-data]: $\mu_p=\log(p\log4)-\log\log p$ (Phase 31 S1),
$\mathrm{MainMu}_{\mathrm{top}}=\sum_{p\in\mathrm{top}(X)}\mu_p/\varphi(d_p)$,
used only as a heuristic proxy for the *untruncated* main mass
(missing-mass estimate $\approx\mathrm{MainMu}_{\mathrm{top}}-\mathrm{Main}_{\mathrm{top}}^Q$).

## 2. Corner table ($X=10^6$, $Q=10^7$ = diagonal) [COMPUTED truncated]

| $k$ | adm | cnt_top | $\nu^{\rm tot}/\nu_{\rm top}$ | Main$_Q$ | Main$_{\rm top}^Q$ | Main_top share | TopSum$_Q$ | TopSum/Main$_Q$ | SmallSum/Main$_Q$ | Dsum/Main$_Q$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | 31267 | 12524 | 2 / 0 | 5.2061 | 0.01939 | 0.00372 | −0.01939 | **−0.00372** | −0.6121 | −0.6158 |
| 18 | 15296 | 5421 | 1 / 0 | 1.4864 | 0.00329 | 0.00221 | −0.00329 | **−0.00221** | −0.3250 | −0.3273 |
| 10 | 17139 | 6973 | 1 / 0 | 1.8913 | 0.00509 | 0.00269 | −0.00509 | **−0.00269** | −0.4686 | −0.4713 |

Facts visible here:

- $\nu_{\rm top}=0$ at the corner (indeed in **every** grid row computed:
  max $\nu_{\rm top}$ over the whole grid is 0 for all $k$), so in-window
  $\operatorname{TopSum}_Q=-\mathrm{Main}_{\rm top}^Q$ **exactly** and the
  truncated top ratio simply restates the truncated top main share.
  All $\nu$ hits at $QMAX$ sit in small($10^6$): $k{=}36$: $p{=}11,q{=}79$,
  $p{=}47,q{=}227$; $k{=}18$: $p{=}137,q{=}191$; $k{=}10$: $p{=}13,q{=}641$.
- TopSum $+$ SmallSum $=$ Dsum holds (max split-identity diff
  $\le2.8\times10^{-17}$; SmallSum is accumulated as Dsum$-$TopSum, so the
  substantive check is the independent Phase 31 total cross-validation, §7),
  and Dsum/Main$_Q$ at the corner reproduces Phase 29
  ($-0.6158/-0.3273/-0.4713$ for $k=36/18/10$).

## 3. Diagonal trend $Q_X=\min(10X,10^7)$ [COMPUTED truncated]

| $k$ | $X$ | TopSum/Main$_Q$ | $\lvert$TopSum$\rvert$ | SmallSum/Main$_Q$ | Dsum/Main$_Q$ | MainMu_top share † |
|---:|---:|---:|---:|---:|---:|---:|
| 36 | 1000 | −0.03959 | 0.09950 | −0.1647 | −0.2043 | 0.1230 |
| 36 | 10000 | −0.01421 | 0.05025 | −0.4203 | −0.4345 | 0.0658 |
| 36 | 100000 | −0.00619 | 0.02695 | −0.5345 | −0.5407 | 0.0467 |
| 36 | $10^6$ | −0.00372 | 0.01939 | −0.6121 | −0.6158 | 0.0371 |
| 18 | 1000 | −0.00968 | 0.00704 | +0.3850 | +0.3754 | 0.0658 |
| 18 | 10000 | −0.00595 | 0.00632 | −0.0528 | −0.0587 | 0.0512 |
| 18 | 100000 | −0.00372 | 0.00458 | −0.1823 | −0.1860 | 0.0343 |
| 18 | $10^6$ | −0.00221 | 0.00329 | −0.3250 | −0.3273 | 0.0270 |
| 10 | 1000 | −0.02021 | 0.01494 | +0.3730 | +0.3528 | 0.0780 |
| 10 | 10000 | −0.00874 | 0.01253 | −0.2939 | −0.3026 | 0.0581 |
| 10 | 100000 | −0.00437 | 0.00758 | −0.4193 | −0.4237 | 0.0416 |
| 10 | $10^6$ | −0.00269 | 0.00509 | −0.4686 | −0.4713 | 0.0334 |

† [COMPUTED mu-model census]: MainMu_top / MainMu_total (see §5).
Full 7-checkpoint diagonal is in the JSON (`diag_staged_Qmin10X_QMAX`);
all three diagonal top ratios decrease monotonically in magnitude from
$X=1000$ to $10^6$, and $\lvert$TopSum$\rvert$ also decreases.

## 4. $Q$-stage reading at $X=10^6$ (truncation severity in top) [COMPUTED truncated]

| $k$ | $Q=10^5$: Main_top / Top/Main | $Q=10^6$ | $Q=10^7$ |
|---:|---:|---:|---:|
| 36 | 0 / 0 | 0.00290 / −0.00065 | 0.01939 / −0.00372 |
| 18 | 0 / 0 | 0.00040 / −0.00032 | 0.00329 / −0.00221 |
| 10 | 0 / 0 | 0.00068 / −0.00039 | 0.00509 / −0.00269 |

At $Q=10^5$ every top prime ($p>5\times10^5>Q$) contributes 0. Even at
$Q=10^7$, Main$_{\rm top}^Q$ is only 3.2% / 1.5% / 1.5% ($k=36/18/10$) of the
$\mu$-model MainMu_top (0.6017 / 0.2140 / 0.3288): **the truncated top main
mass severely undercounts its untruncated proxy**, increasingly so as $X$
grows along $Q=10X$. The diagonal decline in §3 is therefore partly a
truncation-geometry effect — at fixed $X$, TopSum magnitude *grows* with $Q$
(e.g. $X=1000$, $k{=}36$: $\lvert$TopSum$\rvert$ 0.0995 → 0.2057 as
$Q:10^4\to10^7$, ratio settling ≈ −0.052). This is the central caveat; §5
gives the truncation-free proxy reading.

## 5. $\mu$-model top share (bias proxy) [COMPUTED mu-model census]

| $k$ | MainMu_top @ $10^4$ → @ $10^6$ | MainMu_total @ $10^6$ | share @ $10^4$ → @ $10^6$ |
|---:|---:|---:|---:|
| 36 | 0.5879 → 0.6017 | 16.238 | 0.0658 → **0.0371** |
| 18 | 0.2235 → 0.2140 | 7.936 | 0.0512 → **0.0270** |
| 10 | 0.3508 → 0.3288 | 9.856 | 0.0581 → **0.0334** |

MainMu_top is empirically *bounded* (roughly constant $10^4\to10^6$) while
MainMu_total grows ($\sim\log X$), so the $\mu$-model top main share is
declining toward 0 in-window. Under equidistribution the untruncated
TopSum fluctuation would be of heuristic scale
$\sqrt{\mathrm{MainMu}_{\rm top}}\approx0.78/0.46/0.57$ absolute — bounded
in-window, hence $o(\mathrm{Main})$ if Main $\asymp\log X$ — but this is a
model/heuristic statement, not computed $D$-data.

## 6. Bias scales at the corner [COMPUTED truncated]

| $k$ | $\sqrt{\text{missing\_lb}}$/Main$_Q$ (Phase 29 lb via Phase 31) | $\sqrt{\text{MainMu}_{\rm top}-\text{Main}_{\rm top}^Q}$/Main$_Q$ † | corner $\lvert$TopSum$\rvert$/Main$_Q$ |
|---:|---:|---:|---:|
| 36 | 0.288 | 0.147 | 0.00372 |
| 18 | 0.725 | 0.309 | 0.00221 |
| 10 | 0.569 | 0.301 | 0.00269 |

† $\mu$-proxy for missing top mass (model estimate, not a bound).
$\text{missing\_lb}=2.2415/1.1619/1.1579$ ($k=36/18/10$), a certified lower
bound for $\mathrm{Main}_{\rm true}-\mathrm{Main}_Q$ at $(10^6,10^7)$.
**The heuristic missing-term scale exceeds the truncated top ratio by
factors ≈ 77× / 328× / 211× (lb scale).** $\nu^Q$ is frozen (2/1/1) for
$Q\ge10^5$ and one extra $\nu$ hit shifts any corner ratio by
$1/\mathrm{Main}_Q=0.19/0.67/0.53$. Fixed-$Q$ readings freeze for $X\ge Q$.
Hence: truncated sums alone are *inconclusive* about TopSum$_{\rm true}$;
the case for $\to0$ is truncated smallness (§3) **plus** the $\mu$-model
share decline (§5).

## 7. Cross-validation (all in-run; nonzero exit on failure — none failed)

- **Phase 20 adm/$S$:** 0 mismatches at all checkpoints, all $k$; max
  $S$ diff 0.0; final adm $31267/15296/17139$ ($k=36/18/10$ @ $10^6$) ✓.
- **Phase 31 dyadic JSON:** 49/49 grid points per $k$ compared:
  adm and $\nu^Q$ exact, max Main diff $2.2\times10^{-14}$, max Dsum diff
  $1.8\times10^{-14}$, max AbsD diff $2.2\times10^{-14}$; $\nu$-hit $p/q$
  lists at $QMAX$ exact. This validates totals $\mathrm{TopSum}+\mathrm{SmallSum}=\mathrm{Dsum}$.
- **Sieve integrity:** all 189090 hits re-verified by
  $\mathrm{pow}(4,p,q)\equiv k\pmod q$ (0 mismatches); direct enumeration
  $p\le500$, $q\le10^6$: 74 pairs, 0 mismatches. DLP stats identical to
  Phase 31 (664578 primes, 505420 with solution, 854418 pairs, 189090 hits,
  max $q$ with hit 9999469).
- **Characterization/top equivalence:** 0 mismatches (§1).

## 8. Answers

**(1) TopSum/Main trend: →0, bounded, or growing?**
*Decaying/bounded-small in the reachable window*
[COMPUTED truncated]: diagonal TopSum/Main$_Q$ falls monotonically
$-0.0396\to-0.00372$ ($k{=}36$), $-0.00968\to-0.00221$ ($k{=}18$),
$-0.0202\to-0.00269$ ($k{=}10$) from $X=10^3$ to $10^6$, and
$\lvert$TopSum$\rvert$ itself shrinks. The $\mu$-model share likewise
declines (0.0658→0.0371, 0.0512→0.0270, 0.0581→0.0334 from $X=10^4$) with
MainMu_top roughly constant. **Not growing.** Caveat §4/§6: the truncated
diagonal decline is confounded by $Q=10X$ truncation (at fixed $X$ the top
magnitude grows with $Q$ toward the $\mu$ proxy), so “$\to0$” is
*plausible* (mu-supported), not established by truncated $D$-data alone.

**(2) SmallSum/Main trend + consistency.**
SmallSum/Main$_Q$ does **not** decay in-window; its magnitude *grows*
(more negative) along the diagonal: corner $-0.6121/-0.3250/-0.4686$
($k=36/18/10$), from $-0.1647/+0.3850/+0.3730$ at $X=1000$. This is
$\mathrm{Dsum}/\mathrm{Main}_Q-\mathrm{TopSum}/\mathrm{Main}_Q$ with
$\nu$ frozen: SmallSum $=\nu_{\rm small}-\mathrm{Main}_{\rm small}^Q$, and
the top correction is ≤0.004 at the corner. Consistency
TopSum$+$SmallSum $=$ Dsum holds to $\le2.8\times10^{-17}$ in-window, and
the totals match Phase 29 corner Dsum/Main ($-0.62/-0.33/-0.47$) to
$\sim10^{-14}$ via the Phase 31 cross-validation (§7). So essentially *all*
of the truncated deviation sits in SmallSum; what happens to
SmallSum/Main as $Q\to\infty$ (where missing $\nu$ hits must appear) is
outside truncated reach.

**(3) $t_p=1$ fraction.**
At $X=10^6$: $k{=}36$: 26648/31267 = **0.8523**; $k{=}18$: 11580/15296 =
**0.7571**; $k{=}10$: 14754/17139 = **0.8608** [COMPUTED truncated census of
admissible sets]. Stable across checkpoints (e.g. $k{=}36$: 0.8714 @ $10^3$
($n{=}70$) → 0.8523 @ $10^6$; $k{=}18$: 0.7143 ($n{=}35$) → 0.7571).
Phase 31 S1 census at $XMAX=10^7$ gives 0.8536 ($k{=}36$) and 0.7543
($k{=}18$): agreement to 0.14pp / 0.28pp — S1's 75–85% band is validated
for $k=18,36$ (36 sits marginally above 85% at both $XMAX$); $k=10$ (not in
S1) computes to 86.1% here.

## 9. Verdict on TopBlockHyp

**Operationalization:** TopBlockHyp := TopSum$_{\rm true}=o(\mathrm{Main}_{\rm true})$
via the moving split at $X/4$; in-window criteria (predeclared in the script):
corner-diagonal $\lvert$TopSum$\rvert/$Main$_Q\le0.05$ **and** max diagonal
$\lvert$TopSum$\rvert/$Main$_Q\le0.10$ for $X\ge10^4$ **and**
MainMu_top share $\le0.05$ at $XMAX$ and declining vs $X=10^4$
(support$_k$); contradicted if corner ratio $\ge0.20$ or $\mu$-share
$\ge0.20$.

Result: support$_k$ true for all 3 $k$ (corner ratios
0.0037/0.0022/0.0027; diagonal max $\ge10^4$: 0.0142/0.0059/0.0087;
$\mu$-shares 0.0371/0.0270/0.0334, all declining), contradict$_k$ false
for all $k$.

> **Verdict: PLAUSIBLE [COMPUTED truncated]** (3/3 support, 0/3
> contradicted) — *qualified*: `bias_scale_exceeds_top = true` for all
> $k$ (§6), i.e. the heuristic missing-$q>Q$ scale
> $\sqrt{\text{missing mass}}$ dwarfs the truncated top sum, and
> $\nu_{\rm top}^Q\equiv0$ in-window makes TopSum$_Q=-$Main$_{\rm top}^Q$
> there. The top block is negligible in every reachable truncated and
> $\mu$-model reading and shows no growth; a proof of
> TopSum$_{\rm true}=o(\mathrm{Main}_{\rm true})$ would need control of
> the untruncated top $\nu$ hits / missing tail, which truncated
> computation at $Q\le10^7$ does not provide.

Data: `research/phase32/computational/phase32_topblock.json`
(full $X\times Q$ top/small grid, diagonal, $Q$-stage increments at
$XMAX$, $t/\mu$ census per checkpoint, cross-validation records,
bias scales, verdict).
