# Phase 39 — Density Data (S2 Density Computer)

Erdos Problem 479. Base $a=4$. Label: **[COMPUTED exact enumeration to $X=10^6$; Phase 31 S1 reuse to $X=10^7$ for $k=18,36$]**.

Deliverables: `research/phase39/computational/phase39_density.py`, `research/phase39/computational/phase39_density.json` (all numbers below are taken from that JSON), and this file. No Lean files were edited.

## Definitions and sources

- $P_k$ = odd primes $p \nmid k$ with $\operatorname{ord}_p(k)=\operatorname{ord}_p(4)$; $d_p=\operatorname{ord}_p(4)$; $A(X)=\#\{p\in P_k:p\le X\}$; $\pi(X)$ = prime-counting function; $R(X)=\sum_{p\in P_k,p\le X}1/p$; $S(X)=\sum_{p\in P_k,p\le X}1/\varphi(d_p)$.
- DensityHyp tested here: $A(X)\ge c\,\pi(X)$ eventually, for some $c>0$ per $k$ (worst requested $k$ is $k=18$, empirical floor $c=0.19$ used in block guarantees).
- Requested $k$: $36,18,10,6,-30$. Phase 20 (`research/phase20/computational/phase20_reciprocal_attack.json`, $X_{max}=10^6$) contains $a=4,k=36/18/10/-30/-6$ but **not** $k=6$. Checkpoint tables for $k\ne6$ are the Phase-20 values (recomputed identically and exact-matched, see Cross-validation); $k=6$ was recomputed by the identical enumeration (source field `recomputed_k6_missing_in_phase20`). $a=4,k=-6$ is in Phase 20 but outside the requested set and is not tabulated here.
- Phase 31 S1 census: the task parenthetical named `phase31_dyadic.json`; that file is the $D_p$ bias experiment. The S1 dyadic census ($N_j,S_j$ by $2^j\le d_p<2^{j+1}$, to $X=10^7$ for $k=18,36$) is `research/phase31/computational/phase31_s1_dyadic.json`, and that is the file reused/cross-checked here.
- Runtime of `phase39_density.py`: $\approx3$ s [COMPUTED; exact value in JSON `meta.runtime_seconds`]. $\pi(10^6)=78498$, $\pi(10^7)=664579$ (the latter recomputed by sieve in the script for the S1 extension).

## 1. Checkpoint density $A(X)/\pi(X)$ and $R(X)$ vs $\log\log X$  [COMPUTED]

### Ratio $A(X)/\pi(X)$ by checkpoint

| $X$ | $\pi(X)$ | $k=36$ | $k=18$ | $k=10$ | $k=6$ | $k=-30$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1000 | 168 | 0.4167 | 0.2083 | 0.2321 | 0.2321 | 0.2321 |
| 10000 | 1229 | 0.4028 | 0.1969 | 0.2360 | 0.2213 | 0.2116 |
| 50000 | 5133 | 0.3976 | 0.1966 | 0.2190 | 0.2293 | 0.2102 |
| 100000 | 9592 | 0.3981 | 0.1963 | 0.2175 | 0.2266 | 0.2151 |
| 200000 | 17984 | 0.3998 | 0.1964 | 0.2170 | 0.2255 | 0.2122 |
| 500000 | 41538 | 0.3986 | 0.1951 | 0.2182 | 0.2247 | 0.2127 |
| 1000000 | 78498 | 0.3983 | 0.1949 | 0.2183 | 0.2240 | 0.2151 |

### Admissible counts $A(X)$ by checkpoint

| $X$ | $k=36$ | $k=18$ | $k=10$ | $k=6$ | $k=-30$ |
|---:|---:|---:|---:|---:|---:|
| 1000 | 70 | 35 | 39 | 39 | 39 |
| 10000 | 495 | 242 | 290 | 272 | 260 |
| 50000 | 2041 | 1009 | 1124 | 1177 | 1079 |
| 100000 | 3819 | 1883 | 2086 | 2174 | 2063 |
| 200000 | 7190 | 3532 | 3903 | 4055 | 3816 |
| 500000 | 16558 | 8103 | 9064 | 9333 | 8837 |
| 1000000 | 31267 | 15296 | 17139 | 17584 | 16887 |

### Trend summary and $R(X)\sim \text{slope}\cdot\log\log X$ fits

| $k$ | ratio $10^3$ | ratio $10^4$ | ratio $10^6$ | $\Delta_{10^4\to10^6}$ | $\Delta_{10^5\to10^6}$ | range $\ge10^5$ | $R$-fit slope | $R^2$ | slope $-$ final ratio | last local slope |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | 0.4167 | 0.4028 | 0.3983 | -0.0045 | +0.0002 | 0.0017 | 0.3977 | 0.999999 | -0.0006 | 0.3973 |
| 18 | 0.2083 | 0.1969 | 0.1949 | -0.0020 | -0.0015 | 0.0015 | 0.1936 | 0.999964 | -0.0013 | 0.1944 |
| 10 | 0.2321 | 0.2360 | 0.2183 | -0.0176 | +0.0009 | 0.0013 | 0.2188 | 0.999717 | +0.0005 | 0.2178 |
| 6 | 0.2321 | 0.2213 | 0.2240 | +0.0027 | -0.0026 | 0.0026 | 0.2205 | 0.999733 | -0.0035 | 0.2228 |
| -30 | 0.2321 | 0.2116 | 0.2151 | +0.0036 | +0.0001 | 0.0029 | 0.2081 | 0.999677 | -0.0071 | 0.2177 |

- Empirical floors $c_k=\min_{X\ge10^4}$ ratio (checkpoints): $k=36$: 0.3976; $k=18$: 0.1949; $k=10$: 0.2170; $k=6$: 0.2213; $k=-30$: 0.2102.
- The $R$-vs-$\log\log X$ slope is an independent density estimator: if $A(X)\sim c\pi(X)$ then $R(X)\sim c\log\log X$. Here slope $-$ final ratio is within $0.0071$ in absolute value for every requested $k$ (largest: $k=-30$, $-0.0071$; full fits in JSON), and every $R^2\ge0.9996$. Successive local slopes $\Delta R/\Delta\log\log X$ (JSON `local_dR_dloglog_slopes`) stay in a narrow band around the final ratio (e.g. $k=18$: $0.191$–$0.196$ across all checkpoint intervals; $k=36$: $0.396$–$0.401$).
- Small early decline, then flat: $\Delta_{10^3\to10^6}$ is $-0.008$ to $-0.018$ for all $k$, but judged on the eventual regime the picture is stable. Last-decade changes $10^5\to10^6$ are between $-0.0026$ ($k=6$) and $+0.0009$ ($k=10$), and the range over checkpoints $\ge10^5$ is $\le0.0030$ for every $k$. The one exception to flatness at $10^4$ is $k=10$: ratio $0.2360$ at $10^4$ drops to $0.2190$ at $5\times10^4$ ($\Delta_{10^4\to10^6}=-0.0176$), then is flat ($0.2170$–$0.2183$ from $10^5$ on). This $10^4$–$5\times10^4$ transient is reported in the JSON trend fields; it is not hidden by the last-decade stability rule (see Verdict).
- Linear fit of the ratio itself vs $\log\log X$ over $10^3$–$10^6$ has small negative slope ($-0.008$ for $k=6$ to $-0.027$ for $k=10$ per $\log\log$ unit, JSON `fit_ratio_vs_loglogX`, $R^2$ only $0.29$–$0.81$), driven by the earliest checkpoints; the local/last-decade slopes above do not support extrapolating that fit toward $0$ at reachable scales. This finite-range fit caveat is the main reason the SUPPORTED verdict below is a computational verdict, not a proof of a positive limit.

Phase 31 S1 extension (reused census, $k=18,36$; $A$ = sum of dyadic block counts $N_j$):

| $X$ | $k=18$ ratio | $k=36$ ratio |
|---:|---:|---:|
| 1000 | 0.2083 | 0.4167 |
| 10000 | 0.1969 | 0.4028 |
| 100000 | 0.1963 | 0.3981 |
| 1000000 | 0.1949 | 0.3983 |
| 10000000 | 0.1955 | 0.3989 |

At $10^7$ the ratios are $0.1955$ ($k=18$, vs $0.1949$ at $10^6$) and $0.3989$ ($k=36$, vs $0.3983$ at $10^6$): no drift toward $0$ over the extra decade.

## 2. Geometric-block lower-bound simulation  [COMPUTED]

For block ratio $R$ and start $X_0$, blocks are $(R^jX_0,R^{j+1}X_0]$. Inside a block $1/p\ge1/\text{upper}$, so the **empirical lower bound** $\sum_j \text{adm\_block}_j/(R^{j+1}X_0)$ is a valid lower bound for the actual block reciprocal sum, for any $k$. It is compared with (i) the actual $\sum 1/p$ over the same blocks, (ii) the amount guaranteed by cumulative DensityHyp alone, $\max(0,c\pi(\text{upper})-\pi(\text{lower}))$ per block (using $A(\text{upper})\ge c\pi(\text{upper})$ and the trivial $A(\text{lower})\le\pi(\text{lower})$; generically positive only if $cR>1$, and at finite $X$ only if $\pi(Rt)/\pi(t)>1/c$), with global $c=0.19$ and with per-$k$ empirical $c_k$, and (iii) the stronger blockwise variant $c\,\Delta\pi_j$ per block (this assumes blockwise density, which cumulative DensityHyp alone does not imply).

Primary simulation: $X_0=1000$, $R\in\{4,6,10\}$ (note $0.19\cdot4=0.76<1$, $0.19\cdot6=1.14>1$, $0.19\cdot10=1.90>1$). `cumLB` = empirical lower sum, `actual` = actual reciprocal sum over the same blocks, `guar(c=0.19)` = cumulative guaranteed amount, `blockw(c=0.19)` = cumulative blockwise amount. Full per-block rows are in the JSON.

| $k$ | $R$ | last endpoint | blocks | `cumLB` | actual | `cumLB`/actual | `guar(c=0.19)` | `guar(c_k)` | `blockw(c=0.19)` | min block ratio |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | 4 | 256000 | 4 | 0.1260 | 0.2344 | 0.5377 | 0.0000 | 0.0453 | 0.0592 | 0.3962 |
| 36 | 6 | 216000 | 3 | 0.1038 | 0.2291 | 0.4532 | 0.0000 | 0.0622 | 0.0491 | 0.3993 |
| 36 | 10 | 1000000 | 3 | 0.1032 | 0.2757 | 0.3743 | 0.0178 | 0.0795 | 0.0491 | 0.3975 |
| 18 | 4 | 256000 | 4 | 0.0613 | 0.1138 | 0.5383 | 0.0000 | 0.0000 | 0.0592 | 0.1938 |
| 18 | 6 | 216000 | 3 | 0.0515 | 0.1111 | 0.4632 | 0.0000 | 0.0000 | 0.0491 | 0.1956 |
| 18 | 10 | 1000000 | 3 | 0.0505 | 0.1340 | 0.3771 | 0.0178 | 0.0193 | 0.0491 | 0.1947 |
| 10 | 4 | 256000 | 4 | 0.0688 | 0.1297 | 0.5306 | 0.0000 | 0.0000 | 0.0592 | 0.2134 |
| 10 | 6 | 216000 | 3 | 0.0575 | 0.1268 | 0.4534 | 0.0000 | 0.0033 | 0.0491 | 0.2160 |
| 10 | 10 | 1000000 | 3 | 0.0581 | 0.1524 | 0.3813 | 0.0178 | 0.0258 | 0.0491 | 0.2148 |
| 6 | 4 | 256000 | 4 | 0.0708 | 0.1290 | 0.5485 | 0.0000 | 0.0000 | 0.0592 | 0.2232 |
| 6 | 6 | 216000 | 3 | 0.0589 | 0.1261 | 0.4670 | 0.0000 | 0.0047 | 0.0491 | 0.2249 |
| 6 | 10 | 1000000 | 3 | 0.0577 | 0.1523 | 0.3791 | 0.0178 | 0.0271 | 0.0491 | 0.2196 |
| -30 | 4 | 256000 | 4 | 0.0652 | 0.1217 | 0.5362 | 0.0000 | 0.0000 | 0.0592 | 0.2016 |
| -30 | 6 | 216000 | 3 | 0.0545 | 0.1187 | 0.4591 | 0.0000 | 0.0016 | 0.0491 | 0.2049 |
| -30 | 10 | 1000000 | 3 | 0.0550 | 0.1440 | 0.3817 | 0.0178 | 0.0238 | 0.0491 | 0.2083 |

Worst $k$ ($k=18$) block detail, $X_0=1000$ (per-block `adm`, $\pi$-block, ratio, actual $\sum1/p$ in block, lower-bound contribution):

**$R=4$:**

| block | adm | $\pi$-block | ratio | $\sum1/p$ (block) | block$/upper$ | cum. LB | cum. actual |
|---|---:|---:|---:|---:|---:|---:|---:|
| (1000,4000] | 76 | 382 | 0.1990 | 0.0346 | 0.0190 | 0.0190 | 0.0346 |
| (4000,16000] | 258 | 1312 | 0.1966 | 0.0302 | 0.0161 | 0.0351 | 0.0648 |
| (16000,64000] | 882 | 4551 | 0.1938 | 0.0258 | 0.0138 | 0.0489 | 0.0906 |
| (64000,256000] | 3165 | 16112 | 0.1964 | 0.0232 | 0.0124 | 0.0613 | 0.1138 |

**$R=6$:**

| block | adm | $\pi$-block | ratio | $\sum1/p$ (block) | block$/upper$ | cum. LB | cum. actual |
|---|---:|---:|---:|---:|---:|---:|---:|
| (1000,6000] | 125 | 615 | 0.2033 | 0.0443 | 0.0208 | 0.0208 | 0.0443 |
| (6000,36000] | 599 | 3041 | 0.1970 | 0.0362 | 0.0166 | 0.0375 | 0.0805 |
| (36000,216000] | 3024 | 15463 | 0.1956 | 0.0306 | 0.0140 | 0.0515 | 0.1111 |

**$R=10$:**

| block | adm | $\pi$-block | ratio | $\sum1/p$ (block) | block$/upper$ | cum. LB | cum. actual |
|---|---:|---:|---:|---:|---:|---:|---:|
| (1000,10000] | 207 | 1061 | 0.1951 | 0.0548 | 0.0207 | 0.0207 | 0.0548 |
| (10000,100000] | 1641 | 8363 | 0.1962 | 0.0436 | 0.0164 | 0.0371 | 0.0984 |
| (100000,1000000] | 13413 | 68906 | 0.1947 | 0.0355 | 0.0134 | 0.0505 | 0.1340 |

Reading of the simulation:

- **Empirical blocks are genuinely dense:** at $X_0=1000$ every primary block ratio (all requested $k$, all $R$) is $\ge0.1938$ (minimum: $k=18$, $R=4$ block $(16000,64000]$), i.e. blockwise density with essentially the cumulative constants holds empirically at reachable $X$, and $A(\text{upper})\ge0.19\,\pi(\text{upper})$ holds at every primary block endpoint (JSON flag `A_hi_ge_cglob_pi_hi`).
- **Empirical partial-summation LB is order-correct but lossy:** `cumLB`/actual is $0.53$–$0.55$ for $R=4$, $0.45$–$0.47$ for $R=6$, $0.37$–$0.38$ for $R=10$ (coarser blocks lose more, as $1/p\ge1/\text{upper}$ is cruder). Per block the LB contribution is $\approx c/\log(\text{upper})$, harmonic in $j$, hence $\sim\text{const}\cdot\log\log X$ growth — the right shape, with a constant shrunk by the factor above.
- **Cumulative-only guarantee is vacuous at reachable $X$ for $R=4,6$:** with global $c=0.19$, `guar` is $0$ for $R=4$ ($cR=0.76<1$, always vacuous) and still $0$ for $R=6$ at $X_0=1000$ (asymptotically $cR=1.14>1$, but $\pi(6t)/\pi(t)<1/0.19$ at the reachable block starts, since $\pi(Rt)/\pi(t)\to R$ only slowly). Only $R=10$ gives a positive cumulative guarantee at reachable $X$: $0.0178$ (independent of $k$, as it depends only on $\pi$), vs empirical LB $0.051$–$0.103$ and actual $0.134$–$0.276$ over the same $X_0=1000$ ranges. With per-$k$ $c_k$, $R=4$ already gives a positive guarantee for $k=36$ ($c_kR\approx1.59$; `guar(c_k)` $=0.0453$) but $0$ for $k=18,10,6,-30$ at $R=4$.
- **Implication for a proof:** a partial-summation argument using *only* cumulative DensityHyp plus $A(t)\le\pi(t)$ needs $R$ large (at least $10$ at $c=0.19$) and $X_0$ large enough that $\pi(Rt)/\pi(t)>1/c$ quantitatively; at reachable $X$ that route loses a factor $7.5$–$15.5$ against the actual reciprocal sum even for $R=10$ (actual/`guar(c=0.19)` over the same $X_0=1000$ ranges). The empirical blockwise density (block ratios $\approx$ cumulative ratio) is much stronger than cumulative DensityHyp and would give `blockw(c=0.19)` $=0.0591$ ($R=4$, to $256000$), $0.0491$ ($R=6$/$10$ ranges) — still only $0.18$–$0.52$ of actual (depending on $k,R$; ranges: $R=4$: $0.25$–$0.52$, $R=6$: $0.21$–$0.44$, $R=10$: $0.18$–$0.37$). Any geometric-block proof of $R(X)\to\infty$ from DensityHyp must therefore either use larger $R$ / a quantitative $\pi(Rt)-\pi(t)$ input or a short-interval/blockwise density input, not the crude $A(\text{lower})\le\pi(\text{lower})$ subtraction at small $X_0$.
- Supplementary $X_0=100$ (JSON, all $R$): LB/actual ranges $0.52$–$0.55$ ($R=4$), $0.44$–$0.49$ ($R=6$), $0.38$–$0.41$ ($R=10$), i.e. the same picture. The only sub-$0.19$ cumulative ratios at block endpoints occur at small $X$: $k=18$ has $A/pi=0.1795$ at $400$ and $0.1743$ at $600$ (and the smallest supplementary $X_0=100$ block ratio is $k=6$'s $(100,400]$ ratio $0.1698$); the *eventually* qualifier in DensityHyp excludes exactly this regime.

## 3. Sector distribution by $d_p$ size  [COMPUTED]

Shares at $X=10^6$ (recomputed enumeration; $d\le100$ and $d\le1000$ counts/$S$/$R$ exact-match Phase 20 subsequences, see Cross-validation). `cum.` rows are cumulative $d_p\le T$; the last row gives the complementary band $d_p>1000$.

| $k$ | sector | count | count share | $S$ share | $R$ share |
|---:|---|---:|---:|---:|---:|
| 36 | $d\le10$ (cum.) | 3 | 0.0001 | 0.2813 | 0.2773 |
| 36 | $d\le100$ (cum.) | 22 | 0.0007 | 0.5022 | 0.5417 |
| 36 | $d\le1000$ (cum.) | 163 | 0.0052 | 0.6903 | 0.7099 |
| 36 | $d>1000$ (band) | 31104 | 0.9948 | 0.3097 | 0.2901 |
| 18 | $d\le10$ (cum.) | 1 | 0.0001 | 0.3009 | 0.3286 |
| 18 | $d\le100$ (cum.) | 11 | 0.0007 | 0.5233 | 0.5911 |
| 18 | $d\le1000$ (cum.) | 90 | 0.0059 | 0.7172 | 0.7476 |
| 18 | $d>1000$ (band) | 15206 | 0.9941 | 0.2828 | 0.2524 |
| 10 | $d\le10$ (cum.) | 2 | 0.0001 | 0.5644 | 0.5960 |
| 10 | $d\le100$ (cum.) | 11 | 0.0006 | 0.6664 | 0.7027 |
| 10 | $d\le1000$ (cum.) | 97 | 0.0057 | 0.8036 | 0.8176 |
| 10 | $d>1000$ (band) | 17042 | 0.9943 | 0.1964 | 0.1824 |
| 6 | $d\le10$ (cum.) | 1 | 0.0001 | 0.1033 | 0.1250 |
| 6 | $d\le100$ (cum.) | 12 | 0.0007 | 0.4802 | 0.5108 |
| 6 | $d\le1000$ (cum.) | 83 | 0.0047 | 0.6744 | 0.6848 |
| 6 | $d>1000$ (band) | 17501 | 0.9953 | 0.3256 | 0.3152 |
| -30 | $d\le10$ (cum.) | 2 | 0.0001 | 0.3588 | 0.3150 |
| -30 | $d\le100$ (cum.) | 15 | 0.0009 | 0.6277 | 0.6126 |
| -30 | $d\le1000$ (cum.) | 81 | 0.0048 | 0.7604 | 0.7382 |
| -30 | $d>1000$ (band) | 16806 | 0.9952 | 0.2396 | 0.2618 |

Dyadic cumulative masses ($2^j\le d_p<2^{j+1}$; $j\le3$: $d\le15$, $j\le6$: $d\le127$, $j\le9$: $d\le1023$), count and $S$ shares at $10^6$:

| $k$ | $j\le3$ $N$ share | $j\le3$ $S$ share | $j\le6$ $N$ share | $j\le6$ $S$ share | $j\le9$ $N$ share | $j\le9$ $S$ share | median $d_p/p$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 36 | 0.0001 | 0.3120 | 0.0009 | 0.5213 | 0.0054 | 0.6926 | 0.5000 |
| 18 | 0.0001 | 0.3610 | 0.0010 | 0.5518 | 0.0061 | 0.7196 | 0.5000 |
| 10 | 0.0001 | 0.5644 | 0.0008 | 0.6733 | 0.0058 | 0.8047 | 0.5000 |
| 6 | 0.0002 | 0.2685 | 0.0009 | 0.5075 | 0.0048 | 0.6759 | 0.5000 |
| -30 | 0.0002 | 0.4863 | 0.0010 | 0.6365 | 0.0049 | 0.7618 | 0.5000 |

Assessment for the sector-sum density heuristic:

- **Count density lives in large-$d$ sectors, $S$/$R$ mass lives in small-$d$ sectors.** $99.4\%$+ of admissible primes have $d_p>1000$ (median $d_p/p=0.5000$ for every requested $k$; 25th percentile $\approx0.5000$ as well, JSON quantiles), yet $d_p\le1000$ contributes only $83$–$163$ primes per $k$ while carrying $67\%$–$80\%$ of $S$ and $68\%$–$82\%$ of $R$. Even $d_p\le10$ (1–3 primes) carries $10\%$–$56\%$ of $S$. So a sector-sum heuristic calibrated on $S$ (dominated by fixed/small $d$) does **not** by itself yield count density: the $\approx0.19$–$0.40$ density of $P_k$ is produced by the bulk of sectors with $d$ growing with $p$.
- **Fixed-$d$ sectors are finite.** If $\operatorname{ord}_p(4)=d$ then $p\mid\Phi_d(4)$, and admissibility also needs $p\mid\Phi_d(k)$; hence for fixed $d$ there are only finitely many admissible $p$ (divisors of $\gcd(\Phi_d(4),\Phi_d(k))$). Phase 31 S1 reuse confirms this at scale: the number of admissible primes with $j\le9$ ($d\le1023$) is **unchanged** from $10^6$ to $10^7$ — $93$ for $k=18$ and $168$ for $k=36$ at both $X$ — while total counts grow $15296\to129905$ and $31267\to265108$, so the $j\le9$ $S$-share falls ($k=18$: $0.7196\to0.6587$; $k=36$: $0.6926\to0.6332$) purely because $S$ grows elsewhere. Consequently the low-$d$ share of $S$ is a slowly-decaying finite-sector artefact, not a growing density contribution.
- **Heuristic consequence:** a viable DensityHyp proof via sectors must sum a main term over $d$ up to $\asymp p$ (large-$j$ blocks carry $>99\%$ of the count), with the number of admissible primes of exact order $d$ at height $X$ governed by the growing-$d$ regime; fixed-$d$ cyclotomic contributions can affect $S$ and $R$ constants but contribute $O_k(1)$ primes and cannot supply the $c\pi(X)$ count.

## Cross-validation  [COMPUTED]

- Phase 20 adm counts (all 7 checkpoints) and $R$ values: **exact match** for $k=36,18,10,-30$ (max $|\Delta R|=0.0$, i.e. $0.0$ at float precision; max slope diff vs Phase-20 reported $R$-fit $=0.0$). $k=6$ is absent from Phase 20; it is recomputed by the same code path validated exactly on the other four requested $k$.
- Sector counts/S/R for $d\le100$ and $d\le1000$ at $10^6$: exact match vs Phase 20 `subsequence_at_1e6` for all $k$ present there (all counts match: `True`; max diffs $0.0$ in JSON).
- Dyadic blocks ($N_j,S_j$) at $10^6$ vs Phase 31 S1 census: exact $N_j$ match and $S_j$ diff $0.0$ for $k=18,36$ (`all_N_match` $=\{ 18: True, 36: True \}$). S1 checkpoints $10^3,10^4,10^5,10^6$ reproduce the Phase-20 counts/ratios above; $10^7$ is the new reused range.

## Verdict

**SUPPORTED (ratio->positive limit >=0.15)** [COMPUTED, finite range as specified]. Verdict rule (JSON `meta.verdict_rule`): SUPPORTED iff every requested $k$ has final ratio $\ge0.15$, minimum ratio over checkpoints $\ge10^5$ $\ge0.15$, and last-decade stability $|ratio(10^6)-ratio(10^5)|\le0.01$ with range over checkpoints $\ge10^5$ $\le0.01$. Per-$k$ outcome: $k=36$ `stable_positive` (final 0.3983, $\Delta_{10^5\to10^6}$ +0.0002); $k=18$ `stable_positive` (final 0.1949, $\Delta_{10^5\to10^6}$ -0.0015); $k=10$ `stable_positive` (final 0.2183, $\Delta_{10^5\to10^6}$ +0.0009); $k=6$ `stable_positive` (final 0.2240, $\Delta_{10^5\to10^6}$ -0.0026); $k=-30$ `stable_positive` (final 0.2151, $\Delta_{10^5\to10^6}$ +0.0001).

- Worst requested $k$ is $k=18$: final ratio 0.1949, $R$-fit slope 0.1936, and (S1 reuse) ratio $0.1955$ at $10^7$ — comfortably above the $0.15$ floor and flat over the last decade ($10^5\to10^6$: -0.0015) and the extra decade to $10^7$. Global empirical $c=0.19$ is below every requested-$k$ checkpoint ratio at $X\ge10^4$ and below every primary ($X_0=1000$) block ratio.
- Caveats (finite computation, not a proof): (i) DensityHyp is an *eventually* statement; data reach $10^6$ ($10^7$ for $k=18,36$ via S1 reuse) and cannot exclude a later drift — the small negative ratio-vs-$\log\log X$ fits over $10^3$–$10^6$ are early-transient driven (see §1) but are recorded in the JSON. (ii) The $k=10$ drop between $10^4$ and $5\times10^4$ ($-0.0176$ over $10^4\to10^6$) shows $10^4$ is still pre-asymptotic for some $k$; stability is therefore judged on $\ge10^5$, with the $10^4$ change disclosed per $k$. (iii) The geometric-block cumulative guarantee at $c=0.19$ is vacuous for $R=4$ and (at reachable $X_0$) for $R=6$; only $R=10$ yields a positive, but much weaker than empirical, guaranteed reciprocal sum. DensityHyp with $c\approx0.19$ is thus computationally supported as a *statement*, while the crude cumulative-only partial-summation route to $R(X)\to\infty$ is **not** supported at reachable scales without larger $R$, larger $X_0$ with quantitative $\pi(Rt)/\pi(t)$, or blockwise/short-interval density input.

## Reproduction

`python research/phase39/computational/phase39_density.py` regenerates `phase39_density.json` next to the script (standard library only, $\approx3$ s). Phase-20 and Phase-31 S1 inputs are read from the paths in §Definitions; if Phase 20 were absent the script would tabulate recomputed checkpoints for all requested $k$ and report no Phase-20 cross-validation.
