# Phase 31 (S2) — Dyadic blocks by $d_p=\operatorname{ord}_p(4)$ [COMPUTED truncated]

Base $4$, $k\in\{36,18,10\}$, $X$ to $10^6$, $Q$ staged to $10^7$. Every sum below is truncated at $Q$ unless stated; the marker **[COMPUTED truncated]** applies throughout.

## Verdict

**WEAK** — UniDyadicHyp plausibility from the truncated data (`phase31_dyadic.json`, `verdict.label`, predeclared rule in the script).

- $k=36$ at $(X,Q)=(10^6,10^7)$: $\max_j|B_j|/\mathrm{Main}_Q=0.1454$, $\sum_j|B_j|/\mathrm{Main}_Q=0.8690$ → support$_k$ true.
- $k=18$: $\max_j|B_j|/\mathrm{Main}_Q=0.4675$, $\sum_j|B_j|/\mathrm{Main}_Q=1.2623$ → neither support ($\le0.35$) nor contradict ($\ge0.50$).
- $k=10$: $\max_j|B_j|/\mathrm{Main}_Q=0.1542$, $\sum_j|B_j|/\mathrm{Main}_Q=0.4713$ → support$_k$ true.

Hence 2/3 support, 0/3 contradict → **WEAK** (not SUPPORTED, because $k=18$ fails and the regime is low-power; not CONTRADICTED(truncated), because no $k$ reaches $\max_j|B_j|\ge0.5\,\mathrm{Main}_Q$ at the corner). In words: at reachable $X$ the largest dyadic deviation is $\approx15\%$ of $\mathrm{Main}_Q$ for $k=36,10$ but $\approx47\%$ for $k=18$ (driven by a single block containing the sole $\nu$ hit), so $\max_j|B_j|$ is *intermediate* — neither clearly $\ll\mathrm{Main}$ for all $k$ nor $\asymp\mathrm{Main}$ ($\ge\tfrac12\mathrm{Main}$) for two $k$. $\sum_j|B_j|/\mathrm{Main}_Q$ stays bounded ($\le1.88$ on every diagonal checkpoint, $\le1.0$ resp. $0.90$ for $k=10,36$) and does **not** tend to 0. See Bias caveats: the missing $q>Q$ tail has heuristic scale $\sqrt{\text{missing mass}}$ comparable to $\mathrm{Main}_Q$ itself, and $\nu$ is frozen at 2/1/1, so most $B_j^Q=-\mathrm{Main}_j^Q$ exactly — this verdict is about the truncated sums, not the true hypothesis.

## Definitions

For base $4$ and even $k$, $P_k=\{\text{odd primes }p\nmid k:\operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}$, $d_p=\operatorname{ord}_p(4)$, $a_p\in[0,d_p)$ defined by $4^{a_p}\equiv k\pmod p$, $\omega(p)=\#\{\text{prime }q\mid4^p-k:q>p,\ q\nmid d_p\}$, $\nu_p=\#\{\text{such }q:q\equiv a_p\pmod{d_p}\}$, $\mathrm{main}_p=\omega(p)/\varphi(d_p)$ (Phase 29 definitions).

Truncated at $Q$ [COMPUTED truncated]: $\nu_p^Q,\omega_p^Q$ count only $q\in(p,Q]$; $\mathrm{main}_p^Q=\omega_p^Q/\varphi(d_p)$; $D_p^Q=\nu_p^Q-\mathrm{main}_p^Q$. Dyadic block $j$ (unique $j\ge0$ with $2^j\le d_p<2^{j+1}$; $d_p=1\Rightarrow j=0$):

$$B_j^Q(X)=\sum_{p\in P_k,\,p\le X,\,2^j\le d_p<2^{j+1}} D_p^Q,\qquad \mathrm{Main}_j^Q=\sum_{\text{block }j}\mathrm{main}_p^Q,\qquad \mathrm{Main}_Q=\sum_j\mathrm{Main}_j^Q.$$

Reported per checkpoint: $\mathrm{Main}_Q$, $B_j$, shares $\mathrm{Main}_j/\mathrm{Main}_Q$, $\max_j|B_j|/\mathrm{Main}_Q$, $\sum_j|B_j|/\mathrm{Main}_Q$, within-block absolute sums $\sum_{p\in j}|D_p^Q|$, adm/$\nu$/$\omega$ counts. UniDyadicHyp is read here as uniform per-block cancellation $\max_j|B_j^{\text{true}}|=o(\mathrm{Main}^{\text{true}})$ (with $\sum_j|B_j|$ bounded, or $o(\mathrm{Main})$, as the secondary reading in Q3).

## Method

- Phase 29 machinery, adapted: admissible sets/orders/residues identical to Phase 17/22/29; fused single ascending-$q$ DLP+AP-sweep marking sieve to $Q_{\max}=10^7$ (505420 primes $q$ with a solution, 854418 $(q,k)$ solutions, 189090 total hits, largest hitting prime 9999469 — identical stats to Phase 29). Adaptations vs Phase 29: no valuation/MainLb pass (MainLb data are taken from Phase 29 JSON for the bias scales), hits aggregated into dyadic blocks in one $p$-ascending pass with snapshots at each checkpoint, direct completeness check capped at $q\le10^6$ (completeness above $10^6$ is cross-validated against the Phase-29-verified grid).
- Checkpoints $X\in\{1000,10000,50000,100000,200000,500000,1000000\}$ crossed with $Q\in\{10^5,10^6,10^7\}$ stages, thresholds $\{10^4,10^5,5\cdot10^5,10^6,2\cdot10^6,5\cdot10^6,10^7\}$, plus diagonal $Q_X=\min(10X,10^7)$: full $7\times7$ grid per $k$ in the JSON (49 points $\times$ 20 blocks).
- Runtime 172.6 s, exit code 0, inconsistencies 0 (delivered run; an earlier identical run took 182.8 s — all statistics and ratios identical).

## Cross-validation

- **Phase 20 adm counts:** 0 mismatches at all checkpoints, max $S$ diff $5.1\times10^{-14}$; final adm $31267/15296/17139$ @ $10^6$ for $k=36/18/10$ (36: 31267 ✓).
- **Phase 29 $\nu^Q$/grid:** 0 mismatches over all $49$ ($X,Q$) points per $k$ (147 total): adm/$\nu$Sum$_Q$ exact, max diffs $\mathrm{Main}_Q$ $2.2\times10^{-14}$, $D$sum$_Q$ $1.8\times10^{-14}$, Abs$D_Q$ $2.2\times10^{-14}$; $\nu$-hit $p$/$q$ lists at $Q=10^7$ exact ($k=36$: $p=11[q=79],47[227]$; $k=18$: $p=137[191]$; $k=10$: $p=13[641]$).
- **Hit soundness:** all 189090 hits re-verified by $\mathrm{pow}(4,p,q)\equiv k\pmod q$ (0 mismatches). **Direct completeness:** 74 admissible pairs with $p\le500$, direct enumeration over odd primes $q\le10^6$, hit lists identical (0 mismatches).

## Tables [COMPUTED truncated]

### A. Corner $(X,Q)=(10^6,10^7)$

| k | adm | $\nu$Sum | Main$_Q$ | $D$sum$_Q$ | signed/Main | Abs$D$/Main | $\sum_j|B_j|$ | $\sum|B_j|$/Main | $\max_j|B_j|$ | argmax $j$ ($d$-range) | $\max|B_j|$/Main | top-Main $j$ (share) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 36 | 31267 | 2 | 5.2061 | −3.2061 | −0.6158 | 1.0611 | 4.5243 | 0.8690 | 0.7569 | 5 ($[32,64)$) | **0.1454** | 2 (0.3361) |
| 18 | 15296 | 1 | 1.4864 | −0.4864 | −0.3273 | 1.4205 | 1.8763 | 1.2623 | 0.6949 | 5 ($[32,64)$) | **0.4675** | 1 (0.3364) |
| 10 | 17139 | 1 | 1.8913 | −0.8913 | −0.4713 | 0.4713 | 0.8913 | 0.4713 | 0.2917 | 5 ($[32,64)$) | **0.1542** | 2 (0.5287) |

Note the identity $\sum_j|B_j|=|\sum_jB_j|+2\sum_{B_j>0}B_j$: the only positive blocks at the corner are $k=36,j=4$ ($B_4=+0.6591$) and $k=18,j=5$ ($B_5=+0.6949$); $k=10$ has $B_j\le0$ for all $j$ ($B_2=0$ exactly). Hence $\sum_j|B_j|/\mathrm{Main}_Q$ essentially restates $|\text{signed}|/\mathrm{Main}_Q$ plus twice the lone positive block.

### B. Corner blocks: mass and deviation by $j$ (all nonempty $j$; full grid in JSON)

$k=36$ (Main$_Q=5.2061$; empty $j=0,1,19$):

| $j$ | $d$-range | adm$_j$ | Main$_j$ | share | $\nu_j$ | $B_j$ | $|B_j|$/Main$_Q$ |
|---|---|---|---|---|---|---|---|
| 2 | [4,8) | 2 | 1.7500 | 0.3361 | 1 | −0.7500 | 0.1441 |
| 3 | [8,16) | 2 | 0.5333 | 0.1024 | 0 | −0.5333 | 0.1024 |
| 4 | [16,32) | 3 | 0.3409 | 0.0655 | 1 | +0.6591 | 0.1266 |
| 5 | [32,64) | 9 | 0.7569 | 0.1454 | 0 | −0.7569 | 0.1454 |
| 6 | [64,128) | 11 | 0.1635 | 0.0314 | 0 | −0.1635 | 0.0314 |
| 7 | [128,256) | 22 | 0.3118 | 0.0599 | 0 | −0.3118 | 0.0599 |
| 8 | [256,512) | 41 | 0.2654 | 0.0510 | 0 | −0.2654 | 0.0510 |
| 9 | [512,1024) | 78 | 0.2538 | 0.0488 | 0 | −0.2538 | 0.0488 |
| 10 | [1024,2048) | 150 | 0.1946 | 0.0374 | 0 | −0.1946 | 0.0374 |
| 11 | [2048,4096) | 243 | 0.1692 | 0.0325 | 0 | −0.1692 | 0.0325 |
| 12 | [4096,8192) | 485 | 0.1335 | 0.0256 | 0 | −0.1335 | 0.0256 |
| 13 | [8192,16384) | 890 | 0.1005 | 0.0193 | 0 | −0.1005 | 0.0193 |
| 14 | [16384,32768) | 1633 | 0.0802 | 0.0154 | 0 | −0.0802 | 0.0154 |
| 15 | [32768,65536) | 2928 | 0.0580 | 0.0111 | 0 | −0.0580 | 0.0111 |
| 16 | [65536,131072) | 5117 | 0.0465 | 0.0089 | 0 | −0.0465 | 0.0089 |
| 17 | [131072,262144) | 7785 | 0.0300 | 0.0058 | 0 | −0.0300 | 0.0058 |
| 18 | [262144,524288) | 11868 | 0.0178 | 0.0034 | 0 | −0.0178 | 0.0034 |

$k=18$ (Main$_Q=1.4864$; empty $j=0,2,19$):

| $j$ | $d$-range | adm$_j$ | Main$_j$ | share | $\nu_j$ | $B_j$ | $|B_j|$/Main$_Q$ |
|---|---|---|---|---|---|---|---|
| 1 | [2,4) | 1 | 0.5000 | 0.3364 | 0 | −0.5000 | 0.3364 |
| 3 | [8,16) | 1 | 0.1000 | 0.0673 | 0 | −0.1000 | 0.0673 |
| 4 | [16,32) | 1 | 0.0909 | 0.0612 | 0 | −0.0909 | 0.0612 |
| 5 | [32,64) | 4 | 0.3051 | 0.2052 | 1 | +0.6949 | 0.4675 |
| 6 | [64,128) | 8 | 0.0949 | 0.0638 | 0 | −0.0949 | 0.0638 |
| 7 | [128,256) | 15 | 0.0924 | 0.0621 | 0 | −0.0924 | 0.0621 |
| 8 | [256,512) | 17 | 0.0375 | 0.0252 | 0 | −0.0375 | 0.0252 |
| 9 | [512,1024) | 46 | 0.0692 | 0.0465 | 0 | −0.0692 | 0.0465 |
| 10 | [1024,2048) | 68 | 0.0400 | 0.0269 | 0 | −0.0400 | 0.0269 |
| 11 | [2048,4096) | 145 | 0.0435 | 0.0293 | 0 | −0.0435 | 0.0293 |
| 12 | [4096,8192) | 253 | 0.0330 | 0.0222 | 0 | −0.0330 | 0.0222 |
| 13 | [8192,16384) | 474 | 0.0264 | 0.0178 | 0 | −0.0264 | 0.0178 |
| 14 | [16384,32768) | 855 | 0.0189 | 0.0127 | 0 | −0.0189 | 0.0127 |
| 15 | [32768,65536) | 1519 | 0.0143 | 0.0096 | 0 | −0.0143 | 0.0096 |
| 16 | [65536,131072) | 2657 | 0.0105 | 0.0071 | 0 | −0.0105 | 0.0071 |
| 17 | [131072,262144) | 4085 | 0.0069 | 0.0046 | 0 | −0.0069 | 0.0046 |
| 18 | [262144,524288) | 5147 | 0.0031 | 0.0021 | 0 | −0.0031 | 0.0021 |

$k=10$ (Main$_Q=1.8913$; empty $j=1,3,4,19$):

| $j$ | $d$-range | adm$_j$ | Main$_j$ | share | $\nu_j$ | $B_j$ | $|B_j|$/Main$_Q$ |
|---|---|---|---|---|---|---|---|
| 0 | [1,2) | 1 | 0.0000 | 0.0000 | 0 | 0.0000 | 0.0000 |
| 2 | [4,8) | 1 | 1.0000 | 0.5287 | 1 | 0.0000 | 0.0000 |
| 5 | [32,64) | 5 | 0.2917 | 0.1542 | 0 | −0.2917 | 0.1542 |
| 6 | [64,128) | 6 | 0.0904 | 0.0478 | 0 | −0.0904 | 0.0478 |
| 7 | [128,256) | 15 | 0.1118 | 0.0591 | 0 | −0.1118 | 0.0591 |
| 8 | [256,512) | 24 | 0.1194 | 0.0631 | 0 | −0.1194 | 0.0631 |
| 9 | [512,1024) | 48 | 0.0716 | 0.0379 | 0 | −0.0716 | 0.0379 |
| 10 | [1024,2048) | 77 | 0.0523 | 0.0276 | 0 | −0.0523 | 0.0276 |
| 11 | [2048,4096) | 147 | 0.0399 | 0.0211 | 0 | −0.0399 | 0.0211 |
| 12 | [4096,8192) | 250 | 0.0309 | 0.0163 | 0 | −0.0309 | 0.0163 |
| 13 | [8192,16384) | 458 | 0.0216 | 0.0114 | 0 | −0.0216 | 0.0114 |
| 14 | [16384,32768) | 847 | 0.0203 | 0.0107 | 0 | −0.0203 | 0.0107 |
| 15 | [32768,65536) | 1590 | 0.0167 | 0.0088 | 0 | −0.0167 | 0.0088 |
| 16 | [65536,131072) | 2755 | 0.0122 | 0.0065 | 0 | −0.0122 | 0.0065 |
| 17 | [131072,262144) | 4297 | 0.0080 | 0.0042 | 0 | −0.0080 | 0.0042 |
| 18 | [262144,524288) | 6618 | 0.0047 | 0.0025 | 0 | −0.0047 | 0.0025 |

Reading: every block with $\nu_j=0$ satisfies $B_j=-\mathrm{Main}_j$ exactly, so $|B_j|/\mathrm{Main}_Q$ *is* the mass share. The argmax block is $j=5$ for all three $k$ at the corner, but for three different reasons: $k=36$ $j=5$ is the second-largest mass block with no $\nu$ hit; $k=18$ $j=5$ is *positive* ($+0.6949$) because it contains the sole $\nu$ hit $p=137$ ($D_{137}^{10^7}=+0.8125$) outweighing its own Main$_5=0.3051$; $k=10$ $j=5$ is again the largest $\nu$-free mass block, while the dominant mass block $j=2$ (52.9%, a single $p=13$) has $B_2=0$ exactly.

### C. Diagonal $Q_X=\min(10X,10^7)$: trends in $X$

| k | X | $Q_X$ | Main$_Q$ | $\max|B_j|$/Main | argmax $j$ | $\sum|B_j|$/Main | top-Main (share) |
|---|---|---|---|---|---|---|---|
| 36 | 1000 | $10^4$ | 2.5134 | 0.3300 | 4 | 0.8644 | 2 (0.6963) |
| 36 | 10000 | $10^5$ | 3.5368 | 0.2217 | 4 | 0.8779 | 2 (0.4948) |
| 36 | 50000 | $5\!\cdot\!10^5$ | 4.2165 | 0.1860 | 4 | 0.8976 | 2 (0.4150) |
| 36 | 100000 | $10^6$ | 4.3541 | 0.1801 | 4 | 0.9008 | 2 (0.4019) |
| 36 | 200000 | $2\!\cdot\!10^6$ | 4.6202 | 0.1623 | 2 | 0.8524 | 2 (0.3788) |
| 36 | 500000 | $5\!\cdot\!10^6$ | 5.0268 | 0.1492 | 2 | 0.8644 | 2 (0.3481) |
| 36 | 1000000 | $10^7$ | 5.2061 | 0.1454 | 5 | 0.8690 | 2 (0.3361) |
| 18 | 1000 | $10^4$ | 0.7271 | 1.1277 | 5 | 1.8801 | 1 (0.6877) |
| 18 | 10000 | $10^5$ | 1.0624 | 0.7718 | 5 | 1.6023 | 1 (0.4706) |
| 18 | 50000 | $5\!\cdot\!10^5$ | 1.1834 | 0.6929 | 5 | 1.5407 | 1 (0.4225) |
| 18 | 100000 | $10^6$ | 1.2286 | 0.6674 | 5 | 1.5208 | 1 (0.4070) |
| 18 | 200000 | $2\!\cdot\!10^6$ | 1.2610 | 0.6502 | 5 | 1.5074 | 1 (0.3965) |
| 18 | 500000 | $5\!\cdot\!10^6$ | 1.4144 | 0.5134 | 5 | 1.3198 | 1 (0.3535) |
| 18 | 1000000 | $10^7$ | 1.4864 | 0.4675 | 5 | 1.2623 | 1 (0.3364) |
| 10 | 1000 | $10^4$ | 0.7392 | 0.6764 | 2 | 1.0000 | 2 (0.6764) |
| 10 | 10000 | $10^5$ | 1.4339 | 0.1162 | 5 | 0.3026 | 2 (0.6974) |
| 10 | 50000 | $5\!\cdot\!10^5$ | 1.5658 | 0.1064 | 5 | 0.3613 | 2 (0.6387) |
| 10 | 100000 | $10^6$ | 1.7353 | 0.1681 | 5 | 0.4237 | 2 (0.5763) |
| 10 | 200000 | $2\!\cdot\!10^6$ | 1.7784 | 0.1640 | 5 | 0.4377 | 2 (0.5623) |
| 10 | 500000 | $5\!\cdot\!10^6$ | 1.8270 | 0.1596 | 5 | 0.4527 | 2 (0.5473) |
| 10 | 1000000 | $10^7$ | 1.8913 | 0.1542 | 5 | 0.4713 | 2 (0.5287) |

### D. Fixed $X=10^6$, growing $Q$; and fixed $Q=10^7$, growing $X$

| k | $Q$ (at $X=10^6$): Main$_Q$, $\max|B_j|$/Main (argmax), $\sum|B_j|$/Main |
|---|---|
| 36 | $10^5$: 3.6220, 0.2165 (4), 0.8808 · $10^6$: 4.4266, 0.1771 (4), 0.9025 · $10^7$: 5.2061, 0.1454 (5), 0.8690 |
| 18 | $10^5$: 1.0844, 0.7561 (5), 1.5901 · $10^6$: 1.2432, 0.6595 (5), 1.5147 · $10^7$: 1.4864, 0.4675 (5), 1.2623 |
| 10 | $10^5$: 1.4581, 0.1143 (5), 0.3142 · $10^6$: 1.7537, 0.1663 (5), 0.4298 · $10^7$: 1.8913, 0.1542 (5), 0.4713 |

| k | $X$ (at $Q=10^7$): $\max|B_j|$/Main (argmax), $\sum|B_j|$/Main |
|---|---|
| 36 | $10^3$: 0.1897 (5), 0.8291 · $10^4$: 0.1623 (5), 0.8538 · $5\!\cdot\!10^4$: 0.1533 (5), 0.8619 · $10^5$: 0.1507 (5), 0.8642 · $2\!\cdot\!10^5$: 0.1485 (5), 0.8663 · $5\!\cdot\!10^5$: 0.1464 (5), 0.8681 · $10^6$: 0.1454 (5), 0.8690 |
| 18 | $10^3$: 0.5887 (5), 1.3303 · $10^4$: 0.5182 (5), 1.2907 · $5\!\cdot\!10^4$: 0.4888 (5), 1.2742 · $10^5$: 0.4815 (5), 1.2701 · $2\!\cdot\!10^5$: 0.4756 (5), 1.2668 · $5\!\cdot\!10^5$: 0.4703 (5), 1.2639 · $10^6$: 0.4675 (5), 1.2623 |
| 10 | $10^3$: 0.1887 (5), 0.3531 · $10^4$: 0.1663 (5), 0.4298 · $5\!\cdot\!10^4$: 0.1599 (5), 0.4519 · $10^5$: 0.1580 (5), 0.4581 · $2\!\cdot\!10^5$: 0.1563 (5), 0.4642 · $5\!\cdot\!10^5$: 0.1549 (5), 0.4688 · $10^6$: 0.1542 (5), 0.4713 |

Stage increments at $X=10^6$ confirm $\nu$ freezing per block: $\Delta\nu$Sum $=0$ in both decades for every $k$, hence $\Delta B_j=-\Delta\mathrm{Main}_j$ for *every* $j$ (total $\Delta$Main$_Q$: $k=36$: $+0.8046,+0.7795$; $k=18$: $+0.1588,+0.2432$; $k=10$: $+0.2956,+0.1376$; per-block deltas in JSON `stage_increments_at_XMAX`). Growing $Q$ therefore *dilutes* the single positive block (its Main$_j$ grows, $\nu_j$ fixed) and mechanically lowers $\max|B_j|/\mathrm{Main}_Q$ for $k=18$ ($0.7561\to0.4675$) — a truncation artefact, not new cancellation.

## Answers

**(1) $\max_j|B_j|\ll\mathrm{Main}$ or $\asymp\mathrm{Main}$?** Intermediate/mixed at reachable $X$, leaning $\ll$ for two of three $k$. At the corner the ratios are $0.1454$ ($k=36$), $0.4675$ ($k=18$), $0.1542$ ($k=10$): no $k$ reaches the $\asymp$ threshold $0.50$, but $k=18$ is close and exceeds it at every smaller checkpoint on the diagonal ($1.13$ at $X=1000$ down to $0.47$). For $k=36,10$ the ratio declines slowly ($0.33\to0.15$, resp. $0.19\to0.15$ at fixed $Q=10^7$) and saturates near $0.15$ rather than visibly tending to 0; for $k=18$ it declines steadily but is entirely the $j=5$ block containing the single $\nu$ hit $p=137$ (without that hit $B_5$ would be $-0.1175$, ratio $0.079$). So uniform $\max_j|B_j|=o(\mathrm{Main})$ is *not* established by the data, and $\asymp\mathrm{Main}$ failure is *not* established either — hence WEAK.

**(2) Which $j$ carry mass?** The smallest blocks. Cumulative Main$_Q$ shares at the corner: $j\le5$ carries $65.0\%/67.0\%/68.3\%$ ($k=36/18/10$), $j\le9$ carries $84.1\%/86.8\%/89.1\%$, while $j\ge10$ carries only $16.0\%/13.2\%/10.9\%$ despite containing $31099/15203/17039$ of the $31267/15296/17139$ admissible $p$'s. Single top blocks: $j=2$ ($33.6\%$, $k=36$, adm$_2=2$), $j=1$ ($33.6\%$, $k=18$, adm$_1=1$), $j=2$ ($52.9\%$, $k=10$, adm$_2=1$: the single prime $p=13$). Second-largest mass block is $j=5$ for all three ($14.5\%/20.5\%/15.4\%$). Mass per block decays roughly geometrically in $j$ ($\sim$halving every 2–3 blocks beyond $j=9$) because $\mathrm{main}_p^Q=\omega_p^Q/\varphi(d_p)$ with $\varphi(d_p)$ growing with $d_p$ while included hits per $p$ stay $O(1)$. The dyadic deviation question is therefore decided in the truncated window by a handful of small-$p$ blocks ($j\le5$, adm$_j\le9$), not by the bulk of primes.

**(3) Bounded or diverging $\sum_j|B_j|/\mathrm{Main}_Q$?** Bounded in the reachable window, and bounded away from 0 (i.e. $\Theta(1)$, not $o(1)$). Diagonal maxima: $0.9008$ ($k=36$), $1.8801$ ($k=18$), $1.0000$ ($k=10$); whole-grid maxima $0.9025/1.8801/1.0000$. Corner values $0.8690/1.2623/0.4713$. Trends are flat-to-decreasing ($k=18$) or flat-to-slightly-increasing ($k=10$: $0.30\to0.47$ on the diagonal after $X=10^4$; $k=36$: $\approx0.87$ constant) — no divergence signal as $X$ grows by $10^3$ or $Q$ by $10^3$, but also no decay toward 0: since almost every block has $B_j^Q=-\mathrm{Main}_j^Q$, $\sum_j|B_j^Q|\approx\mathrm{Main}_Q$ by construction until missing-tail $\nu$ hits appear. "$\sum_j|B_j|=O(\mathrm{Main})$" is consistent with the data; "$\sum_j|B_j|=o(\mathrm{Main})$" is not (in the truncated sums).

## Bias caveats (read before quoting any ratio) [COMPUTED truncated]

1. **Truncation.** $\nu_p^Q\le\nu_p$, $\omega_p^Q\le\omega(p)$, $\mathrm{Main}_Q\le\mathrm{Main}$ termwise; likewise $\mathrm{Main}_j^Q\le\mathrm{Main}_j$. All ratios are ratios of truncated sums.
2. **Missing-tail identity (per block).** $B_j^{\text{true}}=B_j^Q+\sum_{\text{missing }q>Q\text{ in }j}\bigl(1[q\equiv a_p\bmod d_p]-1/\varphi(d_p)\bigr)$. Under equidistribution of missing prime factors the added term has mean $\approx0$ and heuristic scale $\approx\sqrt{\text{missing main mass in block }j}$. Phase 29 certifies (via MainLb) a total missing mass $\ge2.2415/1.1619/1.1579$ at the corner, i.e. scale $\ge\sqrt{\text{missing\_lb}}=1.4972/1.0779/1.0761$, which is $0.29/0.73/0.57$ times $\mathrm{Main}_Q$ and *larger* than every $\max_j|B_j^Q|$ ($0.7569/0.6949/0.2917$). The true missing mass is larger still (MainLb certifies only one missing prime per incomplete $p$). The missing tail is exactly where cancelling $\nu$ hits must appear; nothing here bounds them.
3. **$\nu$ frozen (Phase 29 issue).** $\nu$Sum$_Q=2/1/1$ for all $k$ already at $Q=10^5$; the only hits are $p=11$ ($j=2$), $p=47$ ($j=4$), $p=137$ ($j=5$), $p=13$ ($j=2$, $D^Q=0$). Consequently $B_j^Q=-\mathrm{Main}_j^Q$ for every $\nu$-free block and $\Delta B_j=-\Delta\mathrm{Main}_j$ at every $Q$-stage increment. Ratios over blocks are then mass shares in disguise, and the $Q$-growth "improvement" for $k=18$ is dilution of one frozen hit, not new cancellation.
4. **Low power / small blocks.** $\mathrm{Main}_Q=5.21/1.49/1.89$ at the corner: one $\nu$ hit shifts any/Main ratio by $1/\mathrm{Main}_Q=0.19/0.67/0.53$. The mass-carrying blocks have adm$_j=1$–$9$ primes; e.g. $k=10$'s top share is one prime. Fixed-$Q$ readings also freeze once $X\ge Q$ ($p>Q$ contribute 0), so $X\to\infty$ at fixed $Q$ is saturation.
5. **What is validated vs not.** Cross-checks validate adm sets, the marking sieve (soundness by powmod on all hits; completeness to $10^6$ directly and to $10^7$ via Phase 29), and all truncated sums. They say nothing about equidistribution of the missing ($q>Q$) factors, which is the unproved UniDyadicHyp content.

## Verdict reasoning (predeclared rule)

Rule (fixed in the script before the run): at $(10^6,10^7)$, support$_k$ := $\max_j|B_j|/\mathrm{Main}_Q\le0.35$ and $\sum_j|B_j|/\mathrm{Main}_Q\le2.0$; contradict$_k$ := $\max_j|B_j|/\mathrm{Main}_Q\ge0.50$; SUPPORTED iff all 3 support$_k$, CONTRADICTED(truncated) iff $\ge2$ contradict$_k$, else WEAK.

- $k=36$: $0.1454$, sum-ratio $0.8690$ → support.
- $k=18$: $0.4675$ (the $j=5$ block with the sole $\nu$ hit; $0.3364$ from the top mass block $j=1$ alone), sum-ratio $1.2623$ → neither.
- $k=10$: $0.1542$, sum-ratio $0.4713$ → support (note: its top mass block $j=2$ has $B_2=0$ by the single-hit identity $1-2/2=0$).

2/3 support, 0/3 contradict → **WEAK**. The secondary boundedness reading ($\sum_j|B_j|/\mathrm{Main}_Q\le2$ on the whole diagonal) holds for all $k$ (max $1.8801$), but $\sum_j|B_j|/\mathrm{Main}_Q\to0$ does not occur at any checkpoint after the first. Given caveats 2–4 (missing scale $\ge0.57\,\mathrm{Main}_Q$ for $k=18,10$; one-hit impact up to $0.67$), the truncated window cannot distinguish true uniform dyadic cancellation from $\max_j|B_j^{\text{true}}|\asymp\mathrm{Main}$: a decisive computation needs $\mathrm{Main}_Q\gg10$ with $\nu$Sum$_Q\gg10$ (or complete factorisation control on the dominant small-$p$ blocks $j\le5$), which $X\le10^6$, $Q\le10^7$ does not reach.

## Files / reproducibility

- Script: `research/phase31/computational/phase31_dyadic.py` (stdlib only; defaults $k\in\{36,18,10\}$, $X_{\max}=10^6$, $Q_{\max}=10^7$; `--qmax 1000000` for the staged fallback).
- Data: `research/phase31/computational/phase31_dyadic.json` (full $X\times Q$ grid with per-$j$ blocks, diagonal, stage increments, top blocks, $\nu$-hit details, cross-validation records, verdict).
- Command: `python research/phase31/computational/phase31_dyadic.py` — delivered run 172.6 s, exit 0, zero inconsistencies/mismatches.
- This report: `research/phase31/PHASE31_DYADIC_BLOCKS.md`. No Lean files were edited.
