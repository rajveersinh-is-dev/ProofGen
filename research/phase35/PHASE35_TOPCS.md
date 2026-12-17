# Phase 35 (S2) — Top-Block Cauchy–Schwarz Overshoot (base 4)

**Status of every truncated quantity below: [COMPUTED truncated].**
Quantities labelled **[COMPUTED mu-model heuristic]** are model
expectations/proxies, never bounds. No Lean files were edited.

> **Verdict: CS_PAIRS_ROUTE_DEAD_IN_TOP_REGIME [COMPUTED truncated]**
> — the proved CS input $|{\rm TopSum}|^2\le N_{\rm top}\sum_{\rm top}{\rm pairs}_p$
> overshoots ${\rm Main}_Q$ by **1443× / 1514× / 1518×** ($k=36/18/10$) at
> the corner $(X,Q)=(10^6,10^7)$, and by $\ge 6$× at *every* diagonal
> checkpoint. The truncated *ideal*-CS ratio ($\sim0.006$–$0.008$) is an
> artefact of frozen $\nu_{\rm top}^Q\equiv0$ and must not be read as
> support (§5).

Deliverables:

- `research/phase35/computational/phase35_topcs.py` — computation (stdlib only)
- `research/phase35/computational/phase35_topcs.json` — full results
- `research/phase35/PHASE35_TOPCS.md` — this report

Reproduction (defaults $X_{\max}=10^6$, $Q_{\max}=10^7$, $k\in\{36,18,10\}$):

```text
python research/phase35/computational/phase35_topcs.py
```

Final run of the delivered script: **exit code 0, runtime 176.665 s**
($<12$ min), `inconsistencies: 0` in the JSON. Core adapted from
`research/phase32/computational/phase32_topblock.py` (admissible sieve,
fused DLP+AP sweep to $Q_{\max}=10^7$, powmod/direct completeness checks);
CS/pairs aggregation, $t_p{=}1$ filter check, cross-validations and
verdict are new.

## 1. Definitions and method

Base $a=4$, $k\in\{36,18,10\}$. $P_k$ = odd primes $p\nmid k$ with
$\operatorname{ord}_p(k)=\operatorname{ord}_p(4)=:d_p$,
$a_p\in[0,d_p)$ with $4^{a_p}\equiv k\pmod p$. Moving split per checkpoint $X$:

$$\operatorname{top}(X)=\{p\in P_k:p\le X,\ 4d_p>X\},\qquad
N_{\rm top}=|\operatorname{top}(X)|\ \text{(exact)},\qquad
\operatorname{TopSum}^Q=\sum_{p\in\operatorname{top}(X)}D_p^Q\ \text{[COMPUTED truncated]}.$$

Truncation exactly as Phase 26/29/31/32, with
$B_Q(p)=\{q\text{ prime}:p<q\le Q,\ q\mid4^p-k,\ q\nmid d_p\}$:

$$\omega_p^Q=|B_Q(p)|,\quad
\nu_p^Q=\#\{q\in B_Q(p):q\equiv a_p\!\!\pmod{d_p}\},\quad
\operatorname{main}_p^Q=\omega_p^Q/\varphi(d_p),\quad
D_p^Q=\nu_p^Q-\operatorname{main}_p^Q,$$

$$\operatorname{pairs}_p^Q=\#\{(q,q')\in B_Q(p)^2:q\equiv q'\!\!\pmod{d_p}\}
=\sum_b N_b^2,\qquad {\rm Main}_Q=\sum_{p\le X}\operatorname{main}_p^Q
\ \text{[COMPUTED truncated]}.$$

Per $(X,Q)$ grid point (checkpoints
$X\in\{10^3,10^4,5{\times}10^4,10^5,2{\times}10^5,5{\times}10^5,10^6\}$; $Q$
over the 7 distinct thresholds $\{10^4,10^5,5{\times}10^5,10^6,2{\times}10^6,
5{\times}10^6,10^7\}$ from stages $\{10^5,10^6,10^7\}$ crossed with the
diagonal $Q_X=\min(10X,10^7)$; 49 points per $k$) the script reports
$N_{\rm top}$, $\sum_{\rm top}{\rm pairs}^Q$, $\sum_{\rm top}\omega^Q$,
$\sum_{\rm top}|D^Q|^2$, $\sum_{\rm top}(\operatorname{main}^Q)^2$,
$|{\rm TopSum}^Q|$, ${\rm Main}_Q$, and the two overshoot factors

$$\text{CS-pairs ratio}=\frac{\sqrt{N_{\rm top}\sum_{\rm top}{\rm pairs}^Q}}{{\rm Main}_Q},
\qquad
\text{CS-ideal ratio}=\frac{\sqrt{N_{\rm top}\sum_{\rm top}|D^Q|^2}}{{\rm Main}_Q}
\quad\text{[COMPUTED truncated]},$$

plus the same bounds measured against $|{\rm TopSum}^Q|$, the
pairs-vs-$D^2$ bound-loss factor $\sqrt{\sum{\rm pairs}^Q/\sum|D^Q|^2}$,
the ratio-1 threshold ${\rm Main}_Q^2/N_{\rm top}$ for $\sum|D^Q|^2$, and
CS-chain checks $|{\rm TopSum}^Q|^2\le N_{\rm top}\sum|D^Q|^2\le
N_{\rm top}\sum{\rm pairs}^Q$ (the second step via the per-prime truncated
bound $|D_p^Q|^2\le{\rm pairs}_p^Q$, counted separately: **0 violations**
over $63{,}702$ admissible $p$ at each of the 7 thresholds; CS chain holds
at all **147** grid points). $\mu$-model proxies
($\mu_p=\log(p\log4)-\log\log p$, $\operatorname{mainMu}_p=\mu_p/\varphi(d_p)$)
are reported alongside, labelled [COMPUTED mu-model heuristic]:
${\rm pairsMu}_{\rm top}=\sum_{\rm top}(\mu_p+\mu_p^2/\varphi_p)$ (Poisson-$\omega$
expectation of pairs), $D2Mu^{\nu0}=\sum(\operatorname{mainMu}_p)^2$,
$D2Mu^{\rm pois}=\sum\operatorname{mainMu}_p(1-1/\varphi_p)$ (uniform-class
expectation of $|D|^2$).

## 2. Corner table $(X,Q)=(10^6,10^7)$ [COMPUTED truncated]

| $k$ | $N_{\rm top}$ | $\sum_{\rm top}{\rm pairs}^Q$ ($=\sum\omega^Q$) | $\sum_{\rm top}|D^Q|^2$ | $|{\rm TopSum}^Q|$ | ${\rm Main}_Q$ | CS-pairs bound | **CS-pairs/Main$_Q$** | CS-ideal/Main$_Q$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | 12,524 | 4,507 | $1.48\times10^{-7}$ | 0.01939 | 5.2061 | 7,513.0 | **1443.1** | 0.00828 |
| 18 | 5,421 | 934 | $1.46\times10^{-8}$ | 0.003289 | 1.4864 | 2,250.2 | **1513.8** | 0.00598 |
| 10 | 6,973 | 1,182 | $3.18\times10^{-8}$ | 0.005089 | 1.8913 | 2,870.9 | **1517.9** | 0.00787 |

Further corner factors:

| $k$ | CS-pairs / $|$TopSum$^Q|$ | CS-ideal / $|$TopSum$^Q|$ | $\sqrt{\sum{\rm pairs}/\sum|D^2|}$ loss | ${\rm Main}_Q^2/N_{\rm top}$ (ratio-1 $\sum|D|^2$ threshold) |
|---:|---:|---:|---:|---:|
| 36 | 387,492 | 2.22 | 174,391 | 0.002164 |
| 18 | 684,203 | 2.70 | 253,010 | 0.000408 |
| 10 | 564,127 | 2.93 | 192,755 | 0.000513 |

Reading:

- $\sum_{\rm top}{\rm pairs}^Q=\sum_{\rm top}\omega^Q$ exactly at the corner
  (no class collisions among top hits at $Q\le10^7$; the run's sole
  collision overall is $k{=}36,p{=}13$ in small, Phase 26). So
  $\sum{\rm pairs}^Q$ is essentially the diagonal count $\sum\omega^Q$,
  while $\sum|D^Q|^2=\sum(\operatorname{main}^Q)^2$ (§5) is smaller by a
  factor $\sim\varphi^2/\omega$ per prime — the $\sqrt{\cdot}$ loss above.
- The pairs-CS bound exceeds not only ${\rm Main}_Q$ (by $\sim$1.5×10³) but
  $|{\rm TopSum}^Q|$ itself (by $\sim$4–7×10⁵). Even a perfect execution of
  the CS step with the *proved* pairs input loses five to six orders of
  magnitude against the quantity it is meant to bound.

## 3. Diagonal trend $Q_X=\min(10X,10^7)$ [COMPUTED truncated]

| $k$ | $X$ | $N_{\rm top}$ | $\sum_{\rm top}{\rm pairs}^Q$ | $\sum_{\rm top}|D^Q|^2$ | CS-pairs/Main$_Q$ | CS-ideal/Main$_Q$ † | heur. pairs/MainMu † | heur. ideal-pois/MainMu † |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | 1,000 | 29 | 21 | $8.3\times10^{-4}$ | 9.82 | 0.0618 | 11.7 | 0.79 |
| 36 | 10,000 | 194 | 108 | $4.3\times10^{-5}$ | 40.9 | 0.0258 | 57.7 | 1.20 |
| 36 | 100,000 | 1,511 | 622 | $2.1\times10^{-6}$ | 222.7 | 0.0130 | 366 | 2.38 |
| 36 | $10^6$ | 12,524 | 4,507 | $1.5\times10^{-7}$ | **1443** | 0.00828 | 2585 | 5.35 |
| 18 | 1,000 | 11 | 2 | $2.9\times10^{-5}$ | 6.45 | 0.0246 | 9.0 | 0.51 |
| 18 | 10,000 | 86 | 16 | $2.9\times10^{-6}$ | 34.9 | 0.0150 | 52.3 | 1.00 |
| 18 | 100,000 | 654 | 126 | $2.2\times10^{-7}$ | 233.7 | 0.00986 | 323 | 1.91 |
| 18 | $10^6$ | 5,421 | 934 | $1.5\times10^{-8}$ | **1514** | 0.00598 | 2289 | 4.29 |
| 10 | 1,000 | 15 | 3 | $1.1\times10^{-4}$ | 9.07 | 0.0554 | 8.1 | 0.53 |
| 10 | 10,000 | 118 | 28 | $1.2\times10^{-5}$ | 40.1 | 0.0259 | 51.9 | 1.07 |
| 10 | 100,000 | 842 | 175 | $5.1\times10^{-7}$ | 221.2 | 0.0119 | 324 | 2.12 |
| 10 | $10^6$ | 6,973 | 1,182 | $3.2\times10^{-8}$ | **1518** | 0.00787 | 2371 | 4.86 |

† CS-ideal column is the misleading truncated artefact (§5);
heur. columns are [COMPUTED mu-model heuristic] ratios to
${\rm MainMu}_{\rm total}$ ($16.24/7.94/9.86$ at $10^6$).

The truncated CS-pairs ratio **grows monotonically** along the diagonal
(full 7-checkpoint rows in JSON `diag_staged_Qmin10X_QMAX`; ranges
$[9.8,1443]$, $[6.5,1514]$, $[9.1,1518]$), already $\ge6$ at $X=10^3$ and
$\ge35$ at $X=10^4$. Mechanism: $N_{\rm top}$ grows ($\sim$40% of admissible
count) and $\sum_{\rm top}{\rm pairs}^Q\approx\sum_{\rm top}\omega^Q$ grows
with the $Q$-window, while ${\rm Main}_Q$ is $O(\log X)$ — the $\sqrt{N_{\rm top}}$
CS loss is multiplied by a pairs sum that is itself $\asymp\sum_{\rm top}\omega$,
not $o({\rm Main}^2/N_{\rm top})$. The $\mu$-heuristic pairs ratio and the
$\mu$-Poisson ideal ratio grow the same way (ideal-pois crosses 1 near
$X=10^4$ and reaches 4–5 at $10^6$).

## 4. $Q$-stage reading at $X=10^6$ [COMPUTED truncated]

| $k$ | $Q=10^5$: $\sum{\rm pairs}_{\rm top}^Q$ / CS-pairs | $Q=10^6$ | $Q=10^7$ |
|---:|---:|---:|---:|
| 36 | 0 / 0 | 592 / 615 | 4,507 / 1443 |
| 18 | 0 / 0 | 103 / 601 | 934 / 1514 |
| 10 | 0 / 0 | 142 / 567 | 1,182 / 1518 |

At $Q=10^5$ every top prime ($p>5\times10^5$) lies outside the window
$(p,Q]$, so the CS sums are **vacuously 0** — a fixed-$Q$ corner reading at
$Q\le X/2$ carries no information and is never quoted as support. As $Q$
grows the pairs overshoot grows (numerator $\sum\omega^Q$ grows faster
than ${\rm Main}_Q$): the $10^7$ corner is, on this evidence, a *lower*
reading of the $Q$-trend, not an inflated one (see §5 for the exact
monotonicity status).

## 5. Bias directions — the honest part (read before quoting)

**Pairs numerator: rigorous lower bound; ratio: not ordered.**
${\rm pairs}_p^Q\le{\rm pairs}_p$ termwise ($B_Q(p)\subseteq{\rm big}(p)$),
${\rm Main}_Q\le{\rm Main}$, and $N_{\rm top}$ is exact. Hence
$\sqrt{N_{\rm top}\sum_{\rm top}{\rm pairs}^Q}$ is a rigorous **lower bound**
for the true pairs-CS numerator — but CS-pairs/Main$_Q$ is a ratio of two
lower bounds, so monotonicity alone does **not** order it against the true
ratio $\sqrt{N_{\rm top}\sum{\rm pairs}_p}/{\rm Main}$. The rigorous content
is the *rescue condition*: pairs-CS could yield ratio $\le1$ (true) only if

$${\rm Main}_{\rm true}\ \ge\ \sqrt{N_{\rm top}\sum_{\rm top}{\rm pairs}_p}
\ \ge\ \sqrt{N_{\rm top}\sum_{\rm top}{\rm pairs}_p^Q}
=\ 7513\ /\ 2250\ /\ 2871\quad(k=36/18/10),$$

i.e. ${\rm Main}_{\rm true}/{\rm Main}_Q\ge1443/1514/1518$, or
${\rm Main}_{\rm true}\ge463/284/291\times{\rm MainMu}_{\rm total}$.
Against this, the certified missing-mass lower bound at the corner is
${\rm missing\_lb}=2.242/1.162/1.158$ (Phase 29 via Phase 32; so
${\rm Main}^{\rm lb}_Q=7.45/2.65/3.05$) and the $\mu$-model total is
$16.24/7.94/9.86$: rescue would require missing main mass
$\approx7508/2249/2869$, i.e. $\approx3350/1935/2478$ times the certified
lower bound. No usable rigorous *upper* bound for ${\rm Main}_{\rm true}$
exists from truncated data, so "dead" is overwhelming quantitative +
model evidence (margin $\sim$10³), not a monotonicity theorem — and the
script's verdict rule additionally requires the $\mu$-heuristic pairs
ratio ($\ge2289$) to clear the same bar, which it does by $\sim$10³.

**$\sum|D^Q|^2$: NOT a lower bound.** $D_p-D_p^Q$ is a signed sum over
missing $q$ of $\big(\mathbf 1[q\equiv a_p]-1/\varphi(d_p)\big)$; per prime
$|D_p^Q|\le|D_p|$ can fail in either direction. Concrete class-count
counterexamples ($\varphi=10$): (i) truncation sees $\varnothing$:
$D^Q=0$; one missing $a$-class hit gives $D=0.9>|D^Q|$.
(ii) truncation sees one $a$-hit: $D^Q=0.9$; eight missing non-$a$ hits give
$\omega=9$, main $=0.9$, $D=0.1<|D^Q|$. So $\sum_{\rm top}|D^Q|^2$ is
**not** a rigorous lower (or upper) bound for $\sum_{\rm top}|D_p|^2$.

Why the truncated ideal ratio is nevertheless $\ll1$ — and why it
*understates* the true ideal overshoot heuristically: $\nu_{\rm top}^Q\equiv0$
on the **entire grid** (all $\nu$ hits at $Q_{\max}$ are $p=11,47$ ($k{=}36$),
$p=137$ ($k{=}18$), $p=13$ ($k{=}10$), all in small; total frozen at 2/1/1),
so $D_p^Q=-\operatorname{main}_p^Q$ on top and
$\sum_{\rm top}|D^Q|^2=\sum_{\rm top}(\operatorname{main}^Q)^2$ **exactly**
(flag verified per grid point; corner values $1.48\times10^{-7}$ /
$1.46\times10^{-8}$ / $3.18\times10^{-8}$). With $\omega^Q$ sparse in the
window $q\le10^7$ and $\varphi(d_p)$ huge on top, this is tiny versus the
ratio-1 threshold ${\rm Main}_Q^2/N_{\rm top}=0.00216/0.000408/0.000513$.
But one missing top $\nu$ hit contributes $\approx(1-\operatorname{main}_{\rm true})^2\approx1$
to $\sum|D_{\rm true}|^2$ — $\sim$460/2450/1950 times the whole threshold —
and the $\mu$ proxy puts the expected missing top-$\nu$ count at
${\rm MainMu}_{\rm top}-{\rm Main}_{\rm top}^Q=0.582/0.211/0.324$
($=269/517/631$ times the $D^2$ headroom; Poisson $P(\ge1$ hit$)\approx
44\%/19\%/28\%$ [COMPUTED mu-model heuristic]). The conditional exception
is exact: *if* $\nu_{{\rm top},{\rm true}}=0$ then $D_p=-\operatorname{main}_p$
on top, $|D_p|\ge\operatorname{main}_p^Q$ termwise, $\sum|D^Q|^2$ is
lower-bound-ish, and the $\mu$-$\nu0$ ideal ratio is $0.042/0.028/0.036$
($\ll1$). That conditional is precisely the unproved missing-tail
statement (the hits would live at $q>Q$, invisible here); it cannot be
assumed as a CS input. Under the uniform-class/Poisson completion
$E|D_p|^2\approx\operatorname{mainMu}_p$, $\sum_{\rm top}|D|^2\approx
{\rm MainMu}_{\rm top}\approx0.60/0.21/0.33$ (bounded, not going to 0 with
the window), and the ideal-CS ratio grows like
$\sqrt{N_{\rm top}\cdot\text{const}}/{\rm MainMu}_{\rm total}\to\infty$
heuristically — already 5.35/4.29/4.86 at the corner. If a top $\nu$ hit is
present at a given $X$, ideal-CS would need
${\rm Main}_{\rm true}\gtrsim\sqrt{N_{\rm top}}\approx112/74/84$ to break
even — again $\sim$7–9× the $\mu$ total. So ideal-CS is at best
*conditional on* $\nu_{{\rm top},{\rm true}}=0$ at every scale, which is not
a available proof input and is heuristically a $\sim$50–80% event per
checkpoint, not a certainty.

**Fixed-$Q$ geometry.** At fixed $Q$ the window $(p,Q]$ empties for
$p\ge Q$; diagonal $Q_X=10X$ readings (§3) are the primary trend, and even
they undercount top $\omega$ severely
(${\rm Main}_{\rm top}^Q/{\rm MainMu}_{\rm top}=3.2\%/1.5\%/1.5\%$ at the corner,
Phase 32). All of this pushes the *true* pairs numerator further up
(pairs$^Q\le$pairs) — the one direction that is rigorous.

## 6. $t_p=1$ filter check: $A(X)=B(X)$

With $A(X)=\{{\rm adm}\ p\le X:\operatorname{ord}_p(4)>X/4\}$ and
$B(X)=\{{\rm adm}\ p\le X:2\,{\rm ord}_p(4)=p-1\ \wedge\ X<4\,{\rm ord}_p(4)\}$
($2d_p=p-1\iff t_p=1$, given $d_p\mid(p-1)/2$), verified by **explicit set
comparison** (sizes, intersection, both differences) at every checkpoint
for every $k$:

- **Required instance $k=36$, $X=10^5$:** $|A|=|B|=1511$,
  $|A\cap B|=1511$, $|A\setminus B|=|B\setminus A|=0$,
  `sets_equal=true` (sorted heads identical, first elements
  $50047,50051,50053,\dots$).
- All 21 (checkpoint × $k$) instances: sets equal, symmetric difference 0;
  e.g. at $X=10^6$: $12524/5421/6973$ for $k=36/18/10$ (JSON
  `per_k[k].tfilter_by_checkpoint`, `run_info.tfilter_check`).
- Why: $d_p\mid(p-1)/2$ for all admissible $p$ (0 failures in-run), so
  $t_p\ge2\Rightarrow d_p\le(p-1)/4\le X/4$ for $p\le X$; hence
  $4d_p>X$ forces $t_p=1$, i.e. $2d_p=p-1$, and $B\subseteq A$ is
  definitional. The computation confirms the characterization rather
  than assuming it; $\operatorname{top}(X)$ is exactly the $t_p=1$
  admissible primes in $(X/2,X]$.

## 7. Cross-validation (in-run; nonzero exit on failure — none failed)

- **Phase 20 adm/$S$:** 0 mismatches at all checkpoints, all $k$; max $S$
  diff $0.0$; final adm $31267/15296/17139$ at $10^6$ ✓.
- **Phase 32 TopSum/Main:** 49/49 grid points per $k$ compared
  (${\rm TopSum}^Q$, ${\rm Main}_Q$ within $10^{-9}$ — max diff $0.0$;
  adm/count${}_{\rm top}$/$\nu_{\rm top}$ exact) ✓.
- **Phase 26 pairs:** $\sum{\rm pairs}^Q$, $\sum\omega^Q$ over all admissible
  $p\le X$ exact and ${\rm Main}_Q$ within $10^{-7}$ at
  $Q\in\{10^5,10^6,10^7\}$, 21 points per $k$: 0 mismatches ✓. (Bonus: this
  validates the new pairs counter against an independent implementation;
  plus an in-run independent `Counter(q mod d_p)` recomputation at
  $Q_{\max}$ for every admissible $p$: 0 mismatches.)
- **Sieve integrity:** all 189,090 hits re-verified by
  $\operatorname{pow}(4,p,q)\equiv k\pmod q$ (0 mismatches); direct
  enumeration $p\le500$, $q\le10^6$: 74 pairs, 0 mismatches. DLP stats
  identical to Phase 31/32 (664,578 primes, 505,420 with solution,
  854,418 pairs, 189,090 hits, max $q$ with hit 9,999,469).
- **Per-prime bound / CS chain:** $|D_p^Q|^2\le{\rm pairs}_p^Q$: 0 violations
  ($63{,}702$ per threshold); CS chain at all 147 grid points ✓.

## 8. Verdict on the CS route in the top regime

Predeclared rule (script docstring): `pairs_ok_k` iff corner CS-pairs
ratio $\le1$; `pairs_dead_k` iff corner ratio $\ge10$ **and**
$\mu$-heuristic pairs ratio to ${\rm MainMu}_{\rm total}\ge10$; verdict
DEAD iff `pairs_dead_k` for all three $k$.

Result: `pairs_dead_k` true for all $k$ (truncated corner ratios
1443/1514/1518; $\mu$-heuristic ratios 2585/2289/2371); `pairs_ok_k`
false for all $k$; the $\mu$-Poisson ideal ratio also $\ge2$ for all $k$
(5.35/4.29/4.86).

> **Verdict: CS_PAIRS_ROUTE_DEAD_IN_TOP_REGIME [COMPUTED truncated].**
> In the top block the Cauchy–Schwarz route cannot deliver
> ${\rm TopSum}=o({\rm Main})$: the proved input
> $|{\rm TopSum}|^2\le N_{\rm top}\sum{\rm pairs}_p$ overshoots
> ${\rm Main}$ by three orders of magnitude already with truncated pairs
> (a rigorous lower bound for the true numerator), growing monotonically
> along the diagonal, and rescue would need ${\rm Main}_{\rm true}$ at
> least $\sim$10³ times its certified/$\mu$-model scale (§5). The loss is
> structural, in two compounding parts: the $\sqrt{N_{\rm top}}$ CS factor
> ($N_{\rm top}\sim10^4$ at the corner) applied to a sum
> $\sum{\rm pairs}_p\approx\sum\omega_p$ that counts every prime factor
> diagonally ($\approx{\rm pairsMu}_{\rm top}\approx1.4\times10^5$ at
> $k{=}36$ by the $\mu$ proxy), whereas the actual top defects are
> $-\operatorname{main}_p$ with $\varphi(d_p)$ huge — a per-prime factor
> $\sim\varphi_p$ between pairs and the class-averaged scale
> ${\rm pairs}_p/\varphi_p$ that the pairs bound discards.
> Even the *ideal* CS step (exact $\sum|D_p|^2$) does not rescue the
> route unconditionally: its truncated $\ll1$ reading is the
> $\nu_{\rm top}^Q\equiv0$ artefact (§5), the uniform-class completion
> overshoots by 4–5× at the corner and grows like
> $\sqrt{N_{\rm top}}/{\rm Main}$, and success would hinge entirely on
> the unproved $\nu_{{\rm top},{\rm true}}=0$ conditional.
>
> Scope note: this kills a *proof strategy*, not the top-block statement.
> Phase 32's truncated finding that $|{\rm TopSum}^Q|/{\rm Main}_Q$ is
> small rests on ${\rm Main}_{\rm top}$ being a tiny share of
> ${\rm Main}$ (top primes have huge $\varphi(d_p)$), a first-moment
> mechanism that CS/second-moment arguments cannot access. Any viable
> proof of ${\rm TopSum}_{\rm true}=o({\rm Main}_{\rm true})$ in the top
> regime must avoid the $N_{\rm top}\sum{\rm pairs}$ (and, unconditionally,
> $N_{\rm top}\sum|D|^2$) losses quantified here.

Data: `research/phase35/computational/phase35_topcs.json`
(full $X\times Q$ CS grid per $k$ (`grid_X_by_Q_topCS`), diagonal rows,
$Q$-stage increments at $XMAX$, $t/\mu$ census and $t$-filter records per
checkpoint, $\mu$-heuristic top sums, cross-validation records against
Phase 20/32/26, bias scales, verdict with Q1–Q3 answers).
