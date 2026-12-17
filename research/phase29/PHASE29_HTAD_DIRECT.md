# Phase 29 (S2) — Direct HT-AD computation [COMPUTED truncated]

Base 4, $k\in\{36,18,10\}$, $X$ to $10^6$, $Q$ staged to $10^7$. Every quantity below is truncated at $Q$ unless explicitly called a lower bound; the marker **[COMPUTED truncated]** applies throughout.

## Verdict

**INCONCLUSIVE** (label in `phase29_htad.json` under `verdict.label`, produced by the predeclared rule in the script).

- $k=36$ at $(X,Q)=(10^6,10^7)$: signed ratio -0.6158, absolute ratio 1.0611, cancellation index 0.4196, $z=-1.405$; support_k=false, contradict_k=false, power_low=true.
- $k=18$ at $(X,Q)=(10^6,10^7)$: signed ratio -0.3273, absolute ratio 1.4205, cancellation index 0.7696, $z=-0.399$; support_k=true, contradict_k=false, power_low=true.
- $k=10$ at $(X,Q)=(10^6,10^7)$: signed ratio -0.4713, absolute ratio 0.4713, cancellation index 0.0000, $z=-0.648$; support_k=false, contradict_k=false, power_low=true.

In words: the absolute sum stays of order $\mathrm{Main}_Q$ (ratios 1.0611, 1.4205, 0.4713 $k=36,18,10$), but the signed sum does **not** visibly cancel toward 0 in the accessible range — its ratio drifts slightly negative as $X$ and $Q$ grow, because no new $\nu$ hits appear at all between $Q=10^5$ and $Q=10^7$. That drift is nevertheless within the $\sqrt{\mathrm{Main}_Q}$ heuristic noise scale ($\mathrm{Main}_Q$ is only 5.2061/1.4864/1.8913), and the omitted $q>Q$ tail is uncontrolled, so the correct label is inconclusive, not contradiction. See the bias discussion below; do not read the truncated ratios as the true HT-AD ratio.

## Definitions

For base $4$ and even $k$, $P_k=\{\text{odd primes }p\nmid k: \operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}$, $d_p=\operatorname{ord}_p(4)$, $a_p\in[0,d_p)$ is defined by $4^{a_p}\equiv k\pmod p$, $\omega(p)=\#\{\text{prime }q\mid 4^p-k:q>p,\ q\nmid d_p\}$, $\nu_p=\#\{\text{such }q:q\equiv a_p\pmod{d_p}\}$, $\mathrm{main}_p=\omega(p)/\varphi(d_p)$.

HT-AD asks whether $\sum_{p\in P_k,p\le X}(\nu_p-\mathrm{main}_p)=o(\mathrm{Main}(X))$. Truncated at $Q$ [COMPUTED truncated]: $\nu_p^Q,\omega_p^Q$ count only prime factors $q\in(p,Q]$; $\mathrm{main}_p^Q=\omega_p^Q/\varphi(d_p)$, $D_p^Q=\nu_p^Q-\mathrm{main}_p^Q$, $\Sigma D^Q=\sum_{p\le X}D_p^Q$, $\Sigma|D^Q|=\sum_{p\le X}|D_p^Q|$, $\mathrm{Main}_Q=\sum_{p\le X}\mathrm{main}_p^Q$. Secondary sensitivity only: $\mathrm{MainLb}_Q$ replaces $\omega_p^Q$ by $\omega_p^Q+1_{\mathrm{rem}_Q(p)>1\text{ certified}}$ (Phase 17/22 formula); it is a rigorous lower bound for the true Main, but $\nu\mathrm{Sum}_Q-\mathrm{MainLb}_Q$ is biased negative by construction (see Bias).

## Method

- Admissible sets, orders $d_p$, residues $a_p$ exactly as Phase 17/22.
- DLP marking (Phase 22 machinery, fused into one ascending-$q$ pass): for odd prime $q\le10^7$, $D=\operatorname{ord}_q(4)$; if $k\in\langle4\rangle\bmod q$ the smallest $a$ with $4^a\equiv k\pmod q$ is found (direct enumeration for $D\le4096$, shared baby-step BSGS otherwise) and $p\equiv a\pmod D$ is swept over admissible $p\le10^6$. 505420 primes $q$ had a solution for at least one $k$ (854418 $(q,k)$ solutions, 189090 total hits; largest prime seen hitting an admissible $p$: 9999469).
- Every hit re-verified by $q$-adic valuations (successive powmods); valuations also certify $\mathrm{rem}_Q(p)>1$ for MainLb.
- Checkpoints: $X\in\{1000,10000,50000,100000,200000,500000,1000000\}$ crossed with $Q\in\{10^5,10^6,10^7\}$, plus the staged diagonal $Q_X=\min(10X,10^7)$ (full $7\times7$ $X\times Q$ grid in the JSON).
- Runtime 186.1s, exit code 0, inconsistencies 0 (delivered run).

## Cross-validation

- **Phase 20 adm counts:** 0 mismatches over all checkpoints for $k=36,18,10$ (max S diff vs Phase20 = 0.0); final adm 31267 / 15296 / 17139 @ $10^6$ (k=36/18/10), matching Phase 20 exactly (36: 31267).
- **Phase 22 at $Q=10^6$:** 0 mismatches; max diffs Main_Q 0.0, MainLb_Q 0.0, $S$ 0.0 (adm/$\nu$ exact, floats within $10^{-9}$; in fact identical).
- **Direct $\nu^Q$ vs $\mathrm{pow}(4,p,q)$:** 74 admissible pairs with $p\le500$, direct enumeration over all odd primes $q\le10^7$; 0 hit-list mismatches, 0 $\nu$ mismatches at every threshold [10000, 100000, 500000, 1000000, 2000000, 5000000, 10000000].
- Q-side internal check: inverted $q>10^6$ inner sums reproduce $\Sigma D^{10^7}-\Sigma D^{10^6}$ at $X=10^6$ to $<10^{-14}$ for all three $k$ (JSON `run_info.qside_internal_checks`).

## Tables [COMPUTED truncated]

### A. Fixed $X=10^6$, growing $Q$

| k | Q | Main_Q | MainLb_Q | nuSum_Q | Dsum_Q | signed/Main_Q | AbsD_Q | Abs/Main_Q | cancel idx | z |
|---|---|---|---|---|---|---|---|---|---|---|
| 36 | 100000 | 3.6220 | 5.7683 | 2 | -1.6220 | -0.4478 | 3.9402 | 1.0878 | 0.5883 | -0.852 |
| 36 | 1000000 | 4.4266 | 6.7682 | 2 | -2.4266 | -0.5482 | 4.7448 | 1.0719 | 0.4886 | -1.153 |
| 36 | 10000000 | 5.2061 | 7.4476 | 2 | -3.2061 | -0.6158 | 5.5243 | 1.0611 | 0.4196 | -1.405 |
| 18 | 100000 | 1.0844 | 2.0720 | 1 | -0.0844 | -0.0778 | 1.8344 | 1.6916 | 0.9540 | -0.081 |
| 18 | 1000000 | 1.2432 | 2.4051 | 1 | -0.2432 | -0.1956 | 1.9932 | 1.6033 | 0.8780 | -0.218 |
| 18 | 10000000 | 1.4864 | 2.6483 | 1 | -0.4864 | -0.3273 | 2.1114 | 1.4205 | 0.7696 | -0.399 |
| 10 | 100000 | 1.4581 | 2.4216 | 1 | -0.4581 | -0.3142 | 0.4581 | 0.3142 | 0.0000 | -0.379 |
| 10 | 1000000 | 1.7537 | 2.9116 | 1 | -0.7537 | -0.4298 | 0.7537 | 0.4298 | 0.0000 | -0.569 |
| 10 | 10000000 | 1.8913 | 3.0492 | 1 | -0.8913 | -0.4713 | 0.8913 | 0.4713 | 0.0000 | -0.648 |

Reading: $\nu\mathrm{Sum}_Q$ does not increase at all from $Q=10^5$ to $10^7$ for any $k$ (2/1/1). Each decade adds $\Delta\mathrm{Main}_Q>0$ with $\Delta\nu=0$, hence $\Delta\Sigma D^Q=-\Delta\mathrm{Main}_Q$ exactly (incremental ratio $-1$ in the JSON `stage_increments_at_XMAX`): k=36 $\Delta$Main $0.8046$ then $0.7795$; k=18 $0.1588$ then $0.2432$; k=10 $0.2956$ then $0.1376$. Under equidistribution the expected $\Delta\nu$ per decade is $\Delta\mathrm{Main}_Q<1$, so observing 0 is unsurprising — but it means the signed ratio moves *away* from 0 as $Q$ grows here. The absolute ratio stays $\asymp1$ (0.31–1.69 across this table).

### B. Fixed $Q=10^7$, growing $X$

| k | X | adm | S | Main_Q | nuSum_Q | Dsum_Q | signed/Main_Q | AbsD_Q | Abs/Main_Q | cancel idx |
|---|---|---|---|---|---|---|---|---|---|---|
| 36 | 1000 | 70 | 1.9454 | 3.9907 | 2 | -1.9907 | -0.4988 | 4.3089 | 1.0797 | 0.5380 |
| 36 | 10000 | 495 | 2.4700 | 4.6634 | 2 | -2.6634 | -0.5711 | 4.9816 | 1.0682 | 0.4653 |
| 36 | 50000 | 2041 | 2.7727 | 4.9389 | 2 | -2.9389 | -0.5951 | 5.2571 | 1.0644 | 0.4410 |
| 36 | 100000 | 3819 | 2.8963 | 5.0216 | 2 | -3.0216 | -0.6017 | 5.3397 | 1.0634 | 0.4341 |
| 36 | 200000 | 7190 | 3.0128 | 5.0983 | 2 | -3.0983 | -0.6077 | 5.4165 | 1.0624 | 0.4280 |
| 36 | 500000 | 16558 | 3.1564 | 5.1697 | 2 | -3.1697 | -0.6131 | 5.4878 | 1.0615 | 0.4224 |
| 36 | 1000000 | 31267 | 3.2582 | 5.2061 | 2 | -3.2061 | -0.6158 | 5.5243 | 1.0611 | 0.4196 |
| 18 | 1000 | 35 | 1.0270 | 1.1804 | 1 | -0.1804 | -0.1529 | 1.8054 | 1.5295 | 0.9001 |
| 18 | 10000 | 242 | 1.2766 | 1.3410 | 1 | -0.3410 | -0.2543 | 1.9660 | 1.4661 | 0.8265 |
| 18 | 50000 | 1009 | 1.4244 | 1.4217 | 1 | -0.4217 | -0.2966 | 2.0467 | 1.4396 | 0.7940 |
| 18 | 100000 | 1883 | 1.4876 | 1.4433 | 1 | -0.4433 | -0.3071 | 2.0683 | 1.4330 | 0.7857 |
| 18 | 200000 | 3532 | 1.5441 | 1.4612 | 1 | -0.4612 | -0.3156 | 2.0862 | 1.4277 | 0.7789 |
| 18 | 500000 | 8103 | 1.6132 | 1.4776 | 1 | -0.4776 | -0.3232 | 2.1026 | 1.4230 | 0.7728 |
| 18 | 1000000 | 15296 | 1.6619 | 1.4864 | 1 | -0.4864 | -0.3273 | 2.1114 | 1.4205 | 0.7696 |
| 10 | 1000 | 39 | 1.9574 | 1.5459 | 1 | -0.5459 | -0.3531 | 0.5459 | 0.3531 | 0.0000 |
| 10 | 10000 | 290 | 2.2472 | 1.7537 | 1 | -0.7537 | -0.4298 | 0.7537 | 0.4298 | 0.0000 |
| 10 | 50000 | 1124 | 2.4038 | 1.8245 | 1 | -0.8245 | -0.4519 | 0.8245 | 0.4519 | 0.0000 |
| 10 | 100000 | 2086 | 2.4634 | 1.8454 | 1 | -0.8454 | -0.4581 | 0.8454 | 0.4581 | 0.0000 |
| 10 | 200000 | 3903 | 2.5367 | 1.8664 | 1 | -0.8664 | -0.4642 | 0.8664 | 0.4642 | 0.0000 |
| 10 | 500000 | 9064 | 2.6085 | 1.8826 | 1 | -0.8826 | -0.4688 | 0.8826 | 0.4688 | 0.0000 |
| 10 | 1000000 | 17139 | 2.6579 | 1.8913 | 1 | -0.8913 | -0.4713 | 0.8913 | 0.4713 | 0.0000 |

Reading: all $\nu$ hits occur at $p\le137$ (Table F), so $\nu\mathrm{Sum}_Q$ is already frozen at $X=1000$ while $\mathrm{Main}_Q$ keeps creeping up from larger $p$; the signed ratio therefore drifts slowly negative with $X$ at fixed $Q$ (e.g. k=36 $-0.4988\to-0.6158$). This is saturation of a truncated sum, not evidence about the true ratio: for fixed $Q$, every $p>Q$ contributes exactly 0 to $D^Q$, so both sums freeze for $X\ge Q$. Most of $\mathrm{Main}_Q$ comes from small $p$ (at $X=1000$, already 76–82% of its $X=10^6$ value, from only 35–70 admissible $p$).

### C. Staged diagonal $Q_X=\min(10X,10^7)$

| k | X | Q_X | Main_Q | nuSum_Q | Dsum_Q | signed/Main_Q | AbsD_Q | Abs/Main_Q |
|---|---|---|---|---|---|---|---|---|
| 36 | 1000 | 10000 | 2.5134 | 2 | -0.5134 | -0.2043 | 2.9225 | 1.1628 |
| 36 | 10000 | 100000 | 3.5368 | 2 | -1.5368 | -0.4345 | 3.8550 | 1.0900 |
| 36 | 50000 | 500000 | 4.2165 | 2 | -2.2165 | -0.5257 | 4.5347 | 1.0755 |
| 36 | 100000 | 1000000 | 4.3541 | 2 | -2.3541 | -0.5407 | 4.6723 | 1.0731 |
| 36 | 200000 | 2000000 | 4.6202 | 2 | -2.6202 | -0.5671 | 4.9384 | 1.0689 |
| 36 | 500000 | 5000000 | 5.0268 | 2 | -3.0268 | -0.6021 | 5.3450 | 1.0633 |
| 36 | 1000000 | 10000000 | 5.2061 | 2 | -3.2061 | -0.6158 | 5.5243 | 1.0611 |
| 18 | 1000 | 10000 | 0.7271 | 1 | 0.2729 | 0.3754 | 1.4771 | 2.0315 |
| 18 | 10000 | 100000 | 1.0624 | 1 | -0.0624 | -0.0587 | 1.8124 | 1.7059 |
| 18 | 50000 | 500000 | 1.1834 | 1 | -0.1834 | -0.1550 | 1.9334 | 1.6338 |
| 18 | 100000 | 1000000 | 1.2286 | 1 | -0.2286 | -0.1860 | 1.9786 | 1.6105 |
| 18 | 200000 | 2000000 | 1.2610 | 1 | -0.2610 | -0.2070 | 2.0110 | 1.5948 |
| 18 | 500000 | 5000000 | 1.4144 | 1 | -0.4144 | -0.2930 | 2.0394 | 1.4419 |
| 18 | 1000000 | 10000000 | 1.4864 | 1 | -0.4864 | -0.3273 | 2.1114 | 1.4205 |
| 10 | 1000 | 10000 | 0.7392 | 1 | 0.2608 | 0.3528 | 0.7392 | 1.0000 |
| 10 | 10000 | 100000 | 1.4339 | 1 | -0.4339 | -0.3026 | 0.4339 | 0.3026 |
| 10 | 50000 | 500000 | 1.5658 | 1 | -0.5658 | -0.3613 | 0.5658 | 0.3613 |
| 10 | 100000 | 1000000 | 1.7353 | 1 | -0.7353 | -0.4237 | 0.7353 | 0.4237 |
| 10 | 200000 | 2000000 | 1.7784 | 1 | -0.7784 | -0.4377 | 0.7784 | 0.4377 |
| 10 | 500000 | 5000000 | 1.8270 | 1 | -0.8270 | -0.4527 | 0.8270 | 0.4527 |
| 10 | 1000000 | 10000000 | 1.8913 | 1 | -0.8913 | -0.4713 | 0.8913 | 0.4713 |

Reading: on the diagonal the signed ratio likewise starts near 0 or positive at $X=1000$ (a single small-$p$ $\nu$ hit outweighs the few negative terms) and then settles to the same negative values as Tables A/B. No $\text{ratio}\to0$ trend is visible in $X$; equally, $|z|=|\Sigma D^Q|/\sqrt{\mathrm{Main}_Q}\le1.41$ everywhere at the corner, so the negative values are within heuristic noise.

### D. Corner sensitivity: MainLb and missing-mass lower bound

| k | Main_Q | MainLb_Q | missing_lb | sqrt(missing_lb) | sqrt(Main_Q) | Dsum_Q | DsumLb_Q | signedLb/MainLb | extra_lb count |
|---|---|---|---|---|---|---|---|---|---|
| 36 | 5.2061 | 7.4476 | 2.2415 | 1.4972 | 2.2817 | -3.2061 | -5.4476 | -0.7315 | 31263 |
| 18 | 1.4864 | 2.6483 | 1.1619 | 1.0779 | 1.2192 | -0.4864 | -1.6483 | -0.6224 | 15295 |
| 10 | 1.8913 | 3.0492 | 1.1579 | 1.0761 | 1.3753 | -0.8913 | -2.0492 | -0.6720 | 17137 |

The MainLb signed sums are lower than the primary signed sums by exactly the missing_lb mass (hence the more negative MainLb signed ratios $-0.73,-0.62,-0.67$) — an artefact of counting a certified missing prime factor in MainLb while omitting its possible $\nu$ hit. They are not a contradiction signal.

### E. Q-side diagnostic: inner $p$-sums for $q>10^6$ ($X=10^6$)

Inverting the markings, $C_q=\sum_{p:\,q\mid4^p-k,\,q>p,\,q\nmid d_p}(1[q\equiv a_p\bmod d_p]-1/\varphi(d_p))$. Over the whole decade $10^6<q\le10^7$ there is **not one** $\nu$ hit for any $k$; every per-$q$ inner sum is a small negative $-\sum1/\varphi$.

| k | bin (q_lo,q_hi] | #q seen | included p-hits | nu hits | sum 1/phi | bin D contrib | #q C_q>0 / <0 |
|---|---|---|---|---|---|---|---|
| 36 | (1000000,5000000] | 6417 | 6887 | 0 | 0.6285 | -0.6285 | 0 / 6417 |
| 36 | (5000000,10000000] | 2614 | 2681 | 0 | 0.1510 | -0.1510 | 0 / 2614 |
| 18 | (1000000,5000000] | 1637 | 1736 | 0 | 0.1781 | -0.1781 | 0 / 1637 |
| 18 | (5000000,10000000] | 619 | 625 | 0 | 0.0651 | -0.0651 | 0 / 619 |
| 10 | (1000000,5000000] | 1802 | 1851 | 0 | 0.0800 | -0.0800 | 0 / 1802 |
| 10 | (5000000,10000000] | 732 | 746 | 0 | 0.0576 | -0.0576 | 0 / 732 |

Largest $q$ seen (5 per $k$; full top-20 per $k$ in JSON): each has a single included $p$ hit and $C_q=-1/\varphi(d_p)$, a tiny negative number.

| k | q | included p count | nu | sum 1/phi | C_q |
|---|---|---|---|---|---|
| 36 | 9999469 | 1 | 0 | 0.000033 | -0.000033 |
| 36 | 9998971 | 1 | 0 | 0.000003 | -0.000003 |
| 36 | 9998719 | 1 | 0 | 0.000003 | -0.000003 |
| 36 | 9998207 | 1 | 0 | 0.000164 | -0.000164 |
| 36 | 9995527 | 1 | 0 | 0.000020 | -0.000020 |
| 18 | 9981463 | 1 | 0 | 0.000005 | -0.000005 |
| 18 | 9977951 | 1 | 0 | 0.000002 | -0.000002 |
| 18 | 9975337 | 1 | 0 | 0.000006 | -0.000006 |
| 18 | 9966137 | 1 | 0 | 0.000021 | -0.000021 |
| 18 | 9965713 | 1 | 0 | 0.000014 | -0.000014 |
| 10 | 9998797 | 1 | 0 | 0.000012 | -0.000012 |
| 10 | 9998587 | 1 | 0 | 0.000004 | -0.000004 |
| 10 | 9983929 | 1 | 0 | 0.000010 | -0.000010 |
| 10 | 9978799 | 1 | 0 | 0.000011 | -0.000011 |
| 10 | 9978791 | 1 | 0 | 0.000006 | -0.000006 |

(Across all 60 top-$q$ entries, exactly one has 2 included $p$ hits; all have $\nu=0$.) So per-$q$ cancellation simply does not occur in the new decade — the positive mass in the totals comes entirely from the old, small-$q$ $\nu$ hits below.

### F. All $\nu^{10^7}$ hits at $X=10^6$ (complete list)

| k | p | d_p | a_p | phi(d_p) | nu primes q | omega_p^Q | D_p^Q |
|---|---|---|---|---|---|---|---|
| 36 | 11 | 5 | 4 | 4 | [79] | 3 | 0.2500 |
| 36 | 47 | 23 | 20 | 22 | [227] | 2 | 0.9091 |
| 18 | 137 | 34 | 21 | 16 | [191] | 3 | 0.8125 |
| 10 | 13 | 6 | 5 | 2 | [641] | 2 | 0.0000 |

Note k=10, $p=13$: the sole $\nu$ hit has $D_p^Q=1-2/2=0$ exactly, and indeed $\max_p D_p^Q=0$ for k=10 — every $D_p^Q\le0$, cancellation index 0, signed ratio $=-$absolute ratio. For k=36 the two positive terms ($p=11$: $+0.25$; $p=47$: $+0.9091$) give Pos$=1.1591$ vs NegAbs$=4.3652$; for k=18 the single hit $p=137$ gives Pos$=0.8125$ vs NegAbs$=1.2989$ at the corner.

## Verdict reasoning (predeclared rule)

Rule (fixed in the script before the run): at $(10^6,10^7)$, support$_k$ := $|$signed$|\le0.35$ and cancel-idx $\ge0.5$ and Abs/Main$_Q\ge0.5$; contradict$_k$ := signed $\le-0.65$ and cancel-idx $<0.35$ and $|z|>2$; SUPPORTS iff all 3 support$_k$, CONTRADICTS (truncated) iff $\ge2$ contradict$_k$, else INCONCLUSIVE.

- k=36: signed -0.6158, cancel 0.4196, $z=-1.405$ — neither (closest to contradict, but $|z|<2$ and signed $>-0.65$).
- k=18: signed -0.3273, cancel 0.7696, Abs/Main 1.4205 — the only support$_k$, driven by one $\nu$ hit at $p=137$.
- k=10: signed -0.4713, cancel 0.0000, Abs/Main 0.4713 — neither (no positive $D_p^Q$ at all).

Hence 1/3 support, 0/3 contradict → **INCONCLUSIVE**. All three $k$ are flagged low-power ($\mathrm{Main}_Q<10$ and $\nu\mathrm{Sum}_Q<10$): one additional $\nu$ hit would move the signed ratio by $1/\mathrm{Main}_Q\approx0.19$ (k=36), $0.67$ (k=18), $0.53$ (k=10). The accessible regime cannot distinguish “ratio $\to0$ slowly” from “ratio $\to$ a negative constant of order $1/\sqrt{\mathrm{Main}_Q}$ noise”.

## Bias caveats (read before quoting any ratio)

1. **Truncation [COMPUTED truncated].** $\nu_p^Q\le\nu_p$, $\omega_p^Q\le\omega(p)$, $\mathrm{Main}_Q\le\mathrm{Main}$ termwise. All signed/absolute ratios above are ratios of truncated sums.
2. **Exact bias identity.** $\Sigma D^Q=\Sigma D_{\text{true}}-\sum_{\text{missing }q}(1[q\equiv a_p\bmod d_p]-1/\varphi(d_p))$, the second sum over prime factors $q>Q$ of $4^p-k$ with $q>p$, $q\nmid d_p$. Under equidistribution of missing prime factors its mean is $\approx0$ with typical size $\approx\sqrt{\mathrm{Main}(X)-\mathrm{Main}_Q(X)}$ — an unknown quantity here, only lower-bounded by $\sqrt{\text{missing\_lb}}$ (1.50/1.08/1.08 at the corner) via MainLb. The true missing mass can be far larger: MainLb certifies only *one* missing prime factor per incomplete $p$, whereas $\omega(p)$ for large $p$ is expected to be several. The empirical per-decade increments $\Delta\mathrm{Main}_Q$ (Table A) measure one decade in $(10^6,10^7]$, not the tail $q>10^7$.
3. **Included-hit noise.** Even ignoring the tail, $\Sigma D^Q$ under equidistribution fluctuates with scale $\approx\sqrt{\mathrm{Main}_Q}$ ($\sum (1/\varphi)(1-1/\varphi)\le\mathrm{Main}_Q$ over included hits); $z$ in the tables uses this scale. It is a heuristic scale, not a proved variance bound under our hypotheses.
4. **MainLb signed series is biased negative** by exactly missing_lb (Table D); use it only as a lower-bound Main and a missing-mass floor.
5. **Fixed-$Q$ freezing and small-$p$ dominance.** At fixed $Q$, $p>Q$ contribute 0, so $X\to\infty$ at fixed $Q$ is saturation, not a ratio limit. Contributions concentrate at small $p$/small $\varphi(d_p)$; the entire $\nu$ count comes from $p\in\{11,47,137,13\}$.
6. **What is validated vs not.** Cross-checks validate the admissible sets, the DLP marking sieve, and $\nu^Q$ against direct powmods. They say nothing about equidistribution of the missing ($q>Q$) factors, which is precisely the unproved HT-AD content.

## Answer to the posed question

“Does the signed sum cancel (ratio $\to0$) while the absolute sum stays $\asymp\mathrm{Main}$?” — **Not in the accessible truncated window.** The absolute sum does stay $\asymp\mathrm{Main}_Q$ (corner ratios 1.06/1.42/0.47, and 0.26–2.03 over the whole grid). The signed ratio, however, shows no trend toward 0 along $X$, along $Q$, or along the diagonal: it is $-0.62/-0.33/-0.47$ at the corner and became slightly *more* negative at every stage, because $\nu\mathrm{Sum}_Q$ never increased beyond $Q=10^5$ while $\mathrm{Main}_Q$ grew. Partial cancellation exists only where a rare small-$p$ $\nu$ hit creates a positive $D_p^Q$ (k=36,18; none for k=10). Because $|\Sigma D^Q|\le1.41\sqrt{\mathrm{Main}_Q}$ and the missing tail is uncontrolled, this neither supports a proof-relevant HT-AD heuristic nor contradicts HT-AD: **INCONCLUSIVE** [COMPUTED truncated]. A decisive computation would need a regime with $\mathrm{Main}_Q\gg10$ and $\nu\mathrm{Sum}_Q\gg10$ (or complete factorisation control on the dominant small $p$), which the present $X\le10^6$, $Q\le10^7$ window does not reach.

## Files / reproducibility

- Script: `research/phase29/computational/phase29_htad.py` (stdlib only; defaults $k\in\{36,18,10\}$, $X_{\max}=10^6$, $Q_{\max}=10^7$).
- Data: `research/phase29/computational/phase29_htad.json` (full $X\times Q$ grid per $k$, diagonal, stage increments, q-side bins/top-20, $\nu$-hit details, cross-validation records, verdict).
- Command: `python research/phase29/computational/phase29_htad.py` — delivered run 186.1s, exit 0, zero inconsistencies/mismatches.
- This report: `research/phase29/PHASE29_HTAD_DIRECT.md`. No Lean files were edited.

