# Phase 26 (S2) — Truncated off-diagonal sums: OffDiag/Main estimates

Base 4, $k \in \{36, 18, 10\}$. All quantities in this report are
**[COMPUTED truncated]** unless explicitly called rigorous. No Lean files
were edited.

Deliverables:

- `research/phase26/computational/phase26_offdiag.py` — computation (stdlib only)
- `research/phase26/computational/phase26_offdiag.json` — full results
- `research/phase26/PHASE26_OFFDIAG.md` — this report

Reproduction (defaults: $X_{\max}=10^6$, $Q_{\max}=10^7$, $k=36,18,10$):

```text
python research/phase26/computational/phase26_offdiag.py
```

Final run of the delivered script: **exit code 0, runtime 146.449 s**
(< 12 min), `inconsistencies: 0` in the JSON. Runtime path: DLP
precomputation over $q \le 10^7$ dominates (~131 s of the total).

## 1. Definitions and method

For admissible primes $p$ (odd primes $p \nmid k$ with
$\operatorname{ord}_p(k)=\operatorname{ord}_p(4)=d_p$ and
$4^{a_p}\equiv k \pmod p$, $\gcd(a_p,d_p)=1$), in the notation of
`bigPrimeDivsFour` (Phase 15 bridge):

- $\mathrm{big}(p)=\{q \text{ prime}: q>p,\ q\mid 4^p-k,\ q\nmid d_p\}$,
  $\omega_p=|\mathrm{big}(p)|$;
- $\mathrm{pairs}_p=\#\{(q,q')\in\mathrm{big}(p)^2: q\equiv q'\pmod{d_p}\}
  =\sum_b N_b^2$ over classes $b\bmod d_p$;
- $\mathrm{main}_p=\omega_p/\varphi(d_p)$,
  $\mathrm{off}_p=(\mathrm{pairs}_p-\omega_p)/\varphi(d_p)
  =\varphi(d_p)^{-1}\sum_b N_b(N_b-1)\ge 0$.

Summed over admissible $p\le X$: $\mathrm{Main}(X)$,
$\mathrm{OffDiag}(X)$, $\sum\mathrm{main}_p^2$, with the Parseval-form
identity (per $p$, hence summed)
$\mathrm{pairs}_p/\varphi_p-\mathrm{main}_p^2
=\mathrm{main}_p+\mathrm{off}_p-\mathrm{main}_p^2$,
i.e. $\sum_p|D_p|^2=\mathrm{Main}+\mathrm{OffDiag}-\sum\mathrm{main}_p^2$
for $|D_p|^2=\varphi_p^{-1}\sum_b(N_b-\mathrm{main}_p)^2$.
**LSQHyp** is $\mathrm{OffDiag}(X)=o(\mathrm{Main}(X))$ for the true sums.

Exact $\omega_p,\mathrm{pairs}_p$ need all prime divisors $q>p$ of
$4^p-k$ (factoring a $\sim 2p$-bit integer). We compute the truncated
analogues [COMPUTED truncated] from
$B_Q(p)=\{q\text{ prime}: p<q\le Q,\ q\mid 4^p-k,\ q\nmid d_p\}$:
$\omega_Q=|B_Q(p)|$, $\mathrm{pairs}_Q=\#\{q\equiv q'\pmod{d_p}\}$ in
$B_Q(p)^2$, $\mathrm{main}_Q=\omega_Q/\varphi(d_p)$,
$\mathrm{off}_Q=(\mathrm{pairs}_Q-\omega_Q)/\varphi(d_p)$, summed to
$\mathrm{Main}_Q(X)$, $\mathrm{OffDiag}_Q(X)$.

Method (Phase 17/21/22/24 machinery, adapted): for each odd prime
$q\le Q$ compute $D_q=\operatorname{ord}_q(4)$ and the discrete log
$a_q(k)$ with $4^{a_q(k)}\equiv k\pmod q$ when it exists (direct
enumeration of $\langle4\rangle$ for $D_q\le 4096$, BSGS above); then
$q\mid4^p-k \iff p\equiv a_q(k)\pmod{D_q}$, swept as arithmetic
progressions over admissible $p\le10^6$ (bytearray membership). Primary
$Q=10^7$ (Phase 24's $q$-range; $q/p\le10$ at $p=X_{\max}$), with
$Q$-cuts $10^5,10^6$ read off the same hit lists. Every emitted hit is
re-verified by `pow(4,p,q)==k%q` (189,090 total hits at $Q\le10^7$,
any $p$). Class counts are exact `Counter(q % d_p)`; $\varphi(d_p)$ is
exact integer totient.

## 2. Bias direction — read this before the ratios

[COMPUTED truncated] $\mathrm{pairs}_Q\le\mathrm{pairs}$ and
$\omega_Q\le\omega$ termwise (missing $q>Q$ can only add), but neither
inequality alone fixes the direction of
$\mathrm{pairs}_Q-\omega_Q$ versus $\mathrm{pairs}-\omega$. The exact
decomposition (write $R=\mathrm{big}(p)\setminus B_Q(p)$, $m=|R|$,
$\mathrm{cross}=\#\{(q,r)\in B_Q\times R:q\equiv r\pmod{d_p}\}$) is

$$
(\mathrm{pairs}_p-\omega_p)-(\mathrm{pairs}_Q-\omega_Q)
=(\mathrm{pairs}_R-m)+2\cdot\mathrm{cross}\ \ge 0,
$$

since $\mathrm{pairs}_R\ge m$ (diagonal pairs). So
$\mathrm{OffDiag}_Q(X)\le\mathrm{OffDiag}(X)$ termwise as a *numerator*.
What is **not** a clean lower bound — and not rigorous in either
direction — is the **ratio** $\mathrm{OffDiag}_Q/\mathrm{Main}_Q$ as an
estimate of $\mathrm{OffDiag}/\mathrm{Main}$:

- the denominator is also truncated ($\mathrm{Main}_Q\le\mathrm{Main}$,
  missing $\sum m/\varphi_p$);
- the missing numerator term $((\mathrm{pairs}_R-m)+2\mathrm{cross})/\varphi_p$
  is unknown without factoring the cofactor of $4^p-k$; heuristically,
  under uniform classes mod $d_p$,
  $\mathbb E[\text{missing}]\approx m(2\omega_Q+m-1)/\varphi_p^2\ge0$,
  but class equidistribution of the large prime factors is unproved;
- at fixed $Q$ the window $(p,Q]$ shrinks as $p\to Q$, so
  $\mathrm{Main}_Q(X)$ saturates (see §4) and large-$X$ ratios are
  dominated by early small $p$, not by the regime $p\approx X$.

Two auxiliary quantities are reported alongside. First,
$\mathrm{Main}^{lb}_Q(X)=\sum_p(\omega_Q+\mathbf 1_{\mathrm{rem}_Q>1})/\varphi_p$
[rigorous lower bound for $\mathrm{Main}(X)$ at $Q=10^7$ on this range]:
$\mathrm{rem}_Q=(4^p-k)/T_Q$ with $T_Q$ the exact $Q$-trial part
(valuations by successive powmod; no capped valuations occurred), so a
certified $\mathrm{rem}_Q>1$ contributes at least one prime factor
$>Q\ge p,d_p$ counted by $\omega_p$ but not $\omega_Q$;
$m_{lb}:=\mathbf 1_{\mathrm{rem}>1}\le m$. Second, heuristic off-diagonal
totals $\mathrm{OffDiag}^{\mathrm{heur}}=\mathrm{OffDiag}_Q+
\sum_p m^*(2\omega_Q+m^*-1)/\varphi_p^2$ for $m^*=m_{lb}$ and the
scenario $m^*=2m_{lb}$ (uniform independent classes) — model estimates,
**not bounds**.

## 3. Results at primary $Q=10^7$ [COMPUTED truncated]

Ratio tables vs $X$. $\sum\mathrm{main}_Q^2$ is the Parseval correction
term; truncated Parseval at $X=10^6$:
$\sum_p(\mathrm{pairs}_Q/\varphi_p-\mathrm{main}_Q^2)
=\mathrm{Main}_Q+\mathrm{OffDiag}_Q-\sum\mathrm{main}_Q^2$ equals
$4.3217$ ($k{=}36$), $1.1698$ ($k{=}18$), $0.8561$ ($k{=}10$)
(identity residual $\le1.8\times10^{-14}$ in floating point).

### $k=36$ — $\mathrm{OffDiag}_Q\equiv1$, ratio $0.251\to0.192$

| $X$ | adm | $\mathrm{Main}_Q$ | $\mathrm{OffDiag}_Q$ | ratio | $\sum\mathrm{main}_Q^2$ |
|---:|---:|---:|---:|---:|---:|
| 1,000 | 70 | 3.9907 | 1 | 0.2506 | 1.8792 |
| 10,000 | 495 | 4.6634 | 1 | 0.2144 | 1.8840 |
| 50,000 | 2,041 | 4.9389 | 1 | 0.2025 | 1.8844 |
| 100,000 | 3,819 | 5.0216 | 1 | 0.1991 | 1.8844 |
| 200,000 | 7,190 | 5.0983 | 1 | 0.1961 | 1.8844 |
| 500,000 | 16,558 | 5.1697 | 1 | 0.1934 | 1.8845 |
| 1,000,000 | 31,267 | 5.2061 | 1 | 0.1921 | 1.8845 |

### $k=18$ — $\mathrm{OffDiag}_Q\equiv0$

| $X$ | adm | $\mathrm{Main}_Q$ | $\mathrm{OffDiag}_Q$ | ratio | $\sum\mathrm{main}_Q^2$ |
|---:|---:|---:|---:|---:|---:|
| 1,000 | 35 | 1.1804 | 0 | 0 | 0.3154 |
| 10,000 | 242 | 1.3410 | 0 | 0 | 0.3165 |
| 50,000 | 1,009 | 1.4217 | 0 | 0 | 0.3166 |
| 100,000 | 1,883 | 1.4433 | 0 | 0 | 0.3166 |
| 200,000 | 3,532 | 1.4612 | 0 | 0 | 0.3166 |
| 500,000 | 8,103 | 1.4776 | 0 | 0 | 0.3166 |
| 1,000,000 | 15,296 | 1.4864 | 0 | 0 | 0.3166 |

### $k=10$ — $\mathrm{OffDiag}_Q\equiv0$

| $X$ | adm | $\mathrm{Main}_Q$ | $\mathrm{OffDiag}_Q$ | ratio | $\sum\mathrm{main}_Q^2$ |
|---:|---:|---:|---:|---:|---:|
| 1,000 | 39 | 1.5459 | 0 | 0 | 1.0339 |
| 10,000 | 290 | 1.7537 | 0 | 0 | 1.0351 |
| 50,000 | 1,124 | 1.8245 | 0 | 0 | 1.0352 |
| 100,000 | 2,086 | 1.8454 | 0 | 0 | 1.0352 |
| 200,000 | 3,903 | 1.8664 | 0 | 0 | 1.0352 |
| 500,000 | 9,064 | 1.8826 | 0 | 0 | 1.0352 |
| 1,000,000 | 17,139 | 1.8913 | 0 | 0 | 1.0352 |

Heuristic correction (uniform classes, $m^*=m_{lb}$; scenario column
$m^*=2m_{lb}$). $\mathrm{OffDiag}^{\mathrm{heur}}$ is essentially flat
in $X$ while $\mathrm{Main}^{lb}$ grows, so both heuristic ratios decline:

| $k$ | $X$ | $\mathrm{Main}^{lb}$ | $\mathrm{OffDiag}^{\mathrm{heur}}_{m_{lb}}$ | heur. ratio | scen2 ratio |
|---:|---:|---:|---:|---:|---:|
| 36 | 1,000 | 4.9194 | 1.14258 | 0.23226 | 0.23223 |
| 36 | 10,000 | 6.1167 | 1.14716 | 0.18754 | 0.18113 |
| 36 | 100,000 | 6.9012 | 1.14754 | 0.16628 | 0.15629 |
| 36 | 1,000,000 | 7.4476 | 1.14759 | 0.15409 | 0.14165 |
| 18 | 1,000 | 1.7074 | 0.06306 | 0.03693 | 0.07595 |
| 18 | 10,000 | 2.1177 | 0.06422 | 0.03032 | 0.06005 |
| 18 | 100,000 | 2.4309 | 0.06432 | 0.02646 | 0.05097 |
| 18 | 1,000,000 | 2.6483 | 0.06433 | 0.02429 | 0.04573 |
| 10 | 1,000 | 2.0034 | 0.03581 | 0.01788 | 0.03900 |
| 10 | 10,000 | 2.5009 | 0.03706 | 0.01482 | 0.03089 |
| 10 | 100,000 | 2.8088 | 0.03716 | 0.01323 | 0.02670 |
| 10 | 1,000,000 | 3.0492 | 0.03717 | 0.01219 | 0.02403 |

Facts behind the tables:

- **Exactly one colliding admissible $p$ in the entire run** at
  $Q=10^7$: $k=36$, $p=13$ ($d_p=6$, $\varphi=2$, $a_p=5$),
  $\omega_Q=2$, $q\in\{4093,4099\}$, both $\equiv1\pmod6$,
  $\mathrm{pairs}_Q-\omega_Q=2$, contribution $2/\varphi=1$.
  (Here $4^{13}-36=4\cdot4093\cdot4099$ exactly, so $\omega_{13}=2$
  also for the true sum.) For $k=18,10$ there are **no** collisions at
  any $Q$-cut: $\sum(\mathrm{pairs}_Q-\omega_Q)=0$ identically.
- $\omega_Q$ distributions at $X=10^6$, $Q=10^7$: $k{=}36$:
  $0{:}19627,\ 1{:}8946,\ 2{:}2196,\ 3{:}421,\ {\ge}4{:}77$ of 31,267;
  $k{=}18$: $12084/2793/387/31/1$ of 15,296;
  $k{=}10$: $13548/3140/407/42/2$ of 17,139. Most admissible $p$ have
  $\omega_Q\le1$ (hence $\mathrm{off}_Q=0$ forced), and $\varphi(d_p)$
  is typically large (medians at $X=10^6$: 127,320 / 124,140 / 131,184),
  so a class collision needs a rare coincidence.
- Uniform-class expectation for the *truncated* numerator,
  $\sum_p\omega_Q(\omega_Q-1)/\varphi_p^2$ at $X=10^6$, is
  $1.0476$ ($k{=}36$; realised $1.0$), $0.0344$ ($k{=}18$; realised $0$),
  $0.5166$ ($k{=}10$; realised $0$). The $k{=}10$ gap is an $O(1)$
  small-$\varphi$ fluctuation (one $\varphi=1$ admissible prime,
  $p=3$, contributes $1$ to $\sum\varphi^{-2}=1.2634$) — a reminder that
  the uniform model is unreliable at the level of individual
  small-$\varphi$ terms, even though the aggregate heuristic missing
  term above is small.
- $\sum_{p\le X}\varphi(d_p)^{-2}$ saturates: $0.3868\to0.3889$
  ($k{=}36$), $0.2718\to0.2728$ ($k{=}18$), $1.2622\to1.2634$
  ($k{=}10$) between $X=10^3$ and $10^6$. Since missing-term heuristics
  are $O(\sum\varphi^{-2})$ per missing prime, this is the mechanism
  behind the flat heuristic rows.

## 4. $Q$-sensitivity and saturation [COMPUTED truncated]

At $X=10^6$:

| $k$ | $Q$ | $\mathrm{Main}_Q$ | $\mathrm{OffDiag}_Q$ | ratio | $\sum\omega_Q$ |
|---:|---:|---:|---:|---:|---:|
| 36 | $10^5$ | 3.6220 | 1 | 0.2761 | 775 |
| 36 | $10^6$ | 4.4266 | 1 | 0.2259 | 5,354 |
| 36 | $10^7$ | 5.2061 | 1 | 0.1921 | 14,922 |
| 18 | $10^5$ | 1.0844 | 0 | 0 | 210 |
| 18 | $10^6$ | 1.2432 | 0 | 0 | 1,303 |
| 18 | $10^7$ | 1.4864 | 0 | 0 | 3,664 |
| 10 | $10^5$ | 1.4581 | 0 | 0 | 218 |
| 10 | $10^6$ | 1.7537 | 0 | 0 | 1,491 |
| 10 | $10^7$ | 1.8913 | 0 | 0 | 4,088 |

The numerator is $Q$-stable (the sole collision has $q=4093,4099\le10^5$;
no new collisions appear up to $10^7$), while the denominator grows with
$Q$ — the truncated ratio *falls* as $Q$ increases. Conversely, at fixed
$Q=10^5$, $\sum\omega_Q$ and $\mathrm{Main}_Q$ are literally frozen for
$X\ge10^5$ (empty window $(p,Q]$), and at $Q=10^6$ they nearly saturate
by $X=10^6$. Fixed-$Q$ ratios at large $X$ therefore measure dilution by
early-$p$ accumulation, not an asymptotic $p\approx X$ regime; $Q=10^7$
only mitigates this.

## 5. Heuristic read on LSQHyp: $o(\mathrm{Main})$ vs $\asymp\mathrm{Main}$

**Heuristic verdict: the data support $\mathrm{OffDiag}=o(\mathrm{Main})$
(LSQHyp), and contradict a heuristic $\mathrm{OffDiag}\asymp\mathrm{Main}$
at these scales — conditional on the truncation + uniform-class model.**
Precisely:

- Truncated: $\mathrm{OffDiag}_Q$ is $O(1)$ (a single collision for
  $k{=}36$, none for $k{=}18,10$) while $\mathrm{Main}$ (already
  $\mathrm{Main}^{lb}$ rigorously) grows from $X=10^3$ to $10^6$;
  ratios decline in $X$ and in $Q$.
- Heuristic completion (missing primes uniform mod $d_p$, $m=m_{lb}$ or
  $2m_{lb}$): total $\mathrm{OffDiag}^{\mathrm{heur}}$ saturates at
  $\approx1.15/0.064/0.037$ with ratios $0.154/0.024/0.012$ at $X=10^6$
  and falling. Under this model $\mathrm{OffDiag}(X)=O(1)$-ish against
  $\mathrm{Main}(X)\to\infty$, i.e. $o(\mathrm{Main})$ with room to spare;
  there is no sign of the $\asymp\mathrm{Main}$ behaviour that would
  falsify LSQHyp at Poisson/uniform scale.

**Caveats (load-bearing).** (1) The true missing primes $q>Q$ are
unfactored: $m$ can exceed $m_{lb}$, and their classes could in
principle collide systematically (all in one class, or with existing
$B_Q(p)$ classes), which the computation cannot exclude — the
decomposition in §2 bounds the missing term only by the trivial
$(\mathrm{pairs}_R-m)+2\mathrm{cross}$, with no usable numerical upper
bound from truncated data. (2) Uniformity of $q\bmod d_p$ for
$q\mid4^p-k$ is a model, not a theorem; small-$\varphi$ terms dominate
and fluctuate (cf. $k{=}10$ above). (3) Fixed-$Q$ saturation (§4) means
the $X$-trend is dilution, not a probe of $p\approx X$ asymptotics; a
genuine probe would need $Q$ growing with $p$ (staged $Q_p$) and
cofactor factorisation. (4) This says nothing about
$\mathrm{err}=o(\mathrm{main})$: truncated Parseval
$\sum|D_p^Q|^2=\mathrm{Main}_Q+\mathrm{OffDiag}_Q-\sum\mathrm{main}_Q^2$
is still $\approx\mathrm{Main}_Q$ (the diagonal term), consistent with
the known Parseval obstruction to absolute-error formulations.
OffDiag here is only the collision excess beyond the diagonal.

## 6. Verification performed

- **Admissible counts vs Phase 20** (`phase20_reciprocal_attack.json`,
  tracks `a=4,k∈{36,18,10}`): counts and $S=\sum1/\varphi(d_p)$ match at
  every checkpoint $10^3,\dots,10^6$ for all three $k$
  ($31{,}267$ / $15{,}296$ / $17{,}139$ at $10^6$; `all_counts_and_S_match=true`).
- **Direct cross-check (no AP filter):** full hit lists over all odd
  primes $q\le10^7$ compared with the sieve for all admissible
  $p\le200$ (36 pairs across $k$), and lists truncated at $10^6$ for
  $200<p\le500$ (38 further pairs, every hit $>10^6$ individually
  powmod-verified): 0 mismatches. Every hit in the full run is also
  individually powmod-verified.
- **$Q=10^6$ cut vs Phase 21/17:** $\sum\omega_Q$, $\sum\mathrm{pairs}_Q$
  ($=$ Phase 21 `sum_n2`) and $\mathrm{Main}_Q$ (`main_q` /
  Phase 17 `main_trial_lower`) match at all shared checkpoints
  (`all_match=true` in JSON).
- **Parseval identity** $\mathrm{Main}_Q+\mathrm{OffDiag}_Q-
  \sum\mathrm{main}_Q^2=\sum(\mathrm{pairs}_Q/\varphi_p-\mathrm{main}_Q^2)$
  checked per checkpoint (max residual $1.8\times10^{-14}$);
  $\mathrm{pairs}_Q-\omega_Q\ge0$ and even at every $p,Q$;
  valuation-capped $p$ count $=0$; `inconsistencies: 0`.

JSON guide: `per_k[k].checkpoints_by_Q["10000000"]` is the primary
table of §3; `"100000"`/`"1000000"` give §4; `collision_details_primary_Q`
lists every colliding $p$ (one entry); `run_info.phase20_comparison`,
`phase21_comparison_Q1e6`, `phase17_comparison_Q1e6_main_trial`,
`crosscheck_direct` record the checks above.
