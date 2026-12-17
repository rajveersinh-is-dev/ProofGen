# Phase 36 (S1) — Composite-Hit Census

**Verdict: NO COMPOSITE HITS OBSERVED in box [COMPUTED truncated]**

Composite Carmichael-divisor supply beyond the Phase 29 prime hits was
censused for base $4$, $k\in\{36,18,10,6\}$, admissible $p\le 10^{6}$,
marked prime divisors $q\le Q$ with $Q$ staged to $10^{7}$. At the
corner $(X,Q)=(10^{6},10^{7})$ there are **0 composite hits**,
**0 Carmichael subsets** (before the congruence filter), **0 p with a
composite hit**, and **0 new p** (composite hit at a $p$ with prime
$\nu_p^Q=0$) for every $k$. The same holds at every checkpoint
$X\in\{10^{3},10^{4},5\cdot10^{4},10^{5},2\cdot10^{5},5\cdot10^{5},10^{6}\}$
and every $Q\in\{10^{5},10^{6},10^{7}\}$. All counts in this report are
[COMPUTED truncated] lower bounds (see §7): prime divisors $q>Q$ (and,
in the true universe, larger subsets) are omitted and can only add
hits, so a zero count is a lower bound of $0$, not nonexistence.

Deliverables: `research/phase36/computational/phase36_comp.py`,
`research/phase36/computational/phase36_comp.json`,
`research/phase36/PHASE36_COMP_CENSUS.md` (this file). No Lean files
were edited.

## 1. Question and definitions

The Phase 13 supply theorem `carmichael_divisor_mem_A`
(`ProofGen/Erdos479/Phase13FactorizedTarget.lean`) says: for even $k$,
an admissible prime $p$ (odd prime $p\nmid k$ with
$\operatorname{ord}_p(4)=\operatorname{ord}_p(k)$; `admLeFour`), if
$M>1$ is odd, squarefree, coprime to $p$, $M\mid 4^{p}-k$,
$M\equiv a_p\pmod{d_p}$ where $d_p=\operatorname{ord}_p(4)$ and
$4^{a_p}\equiv k\pmod p$, and $r-1\mid M-1$ for every prime $r\mid M$
(Korselt/Carmichael condition), then $2pM\in A(k)$.
Prime $M=q$ are the Phase 29 prime hits $\nu_p$; composite $M$ with
$\ge2$ prime factors would be new supply beyond prime hits.

Following the Phase 29 universe, per admissible $p$ let

$$B_Q(p)=\{\text{prime }q:\ p<q\le Q,\ q\mid 4^{p}-k,\ q\nmid d_p\}
\quad\text{[COMPUTED truncated]},$$

$\omega_p^Q=|B_Q(p)|$, $\nu_p^Q=\#\{q\in B_Q(p):q\equiv a_p\pmod{d_p}\}$
(Phase 29 prime hits), and

$$\nu_p^{\mathrm{comp},Q}
 =\#\{M:\ M\text{ a product of }\ge2\text{ distinct primes from }B_Q(p),
 \ \forall r\mid M:\ r-1\mid M-1,\ M\equiv a_p\!\!\pmod{d_p}\}
 \quad\text{[COMPUTED truncated]}.$$

We also report $\nu_p^{\mathrm{tot},Q}=\nu_p^Q+\nu_p^{\mathrm{comp},Q}$
(total incl. primes), sums $\sum_p\nu_p^{\mathrm{comp},Q}(X)$ over
admissible $p\le X$, $\#\{p:\nu_p^{\mathrm{comp},Q}>0\}$, and
$\#\{p:\nu_p^{\mathrm{comp},Q}>0,\ \nu_p^Q=0\}$ ("new p" at the same
truncation $Q$). Factors are automatically odd ($q>p>2$) and coprime to
$p$ ($q\ne p$). The condition $q\nmid d_p$ is vacuous given $q>p$,
since $d_p\mid p-1$ implies $d_p\le p-1<q$; it is retained in code for
definitional fidelity.

**Size 2 is impossible in general.** For distinct odd primes $r,s$:
$rs-1\equiv s-1\pmod{r-1}$ and $rs-1\equiv r-1\pmod{s-1}$, so
$r-1\mid rs-1$ and $s-1\mid rs-1$ force $r-1\mid s-1$ and
$s-1\mid r-1$, hence $r=s$. Composite Carmichael hits therefore need
$\ge3$ prime factors (as for Carmichael numbers). The enumeration
checks size-2 subsets explicitly anyway, and finds 0, as it must.

## 2. Method

The script reuses the Phase 29 fused marking machinery
(`research/phase29/computational/phase29_htad.py`, itself the
Phase 17/22 sieve): for each odd prime $q\le Q_{\max}$,
$D=\operatorname{ord}_q(4)$ and the solution $a$ of
$4^{a}\equiv k\pmod q$ in $\langle4\rangle$ give
$q\mid4^{p}-k\iff p\equiv a\pmod D$, swept as an arithmetic progression
over admissible $p\le X_{\max}$. Defaults reproduce the delivered JSON:
$k\in\{36,18,10,6\}$, $X_{\max}=10^{6}$, $Q_{\max}=10^{7}$,
checkpoints as above, $Q$-stages $\{10^{5},10^{6},10^{7}\}$.

Per admissible $p$ and per $Q$-stage, subsets of $B_Q(p)$ of size
$2$ to $5$ are enumerated when $\omega_p^Q\le10$, else to size $4$
(size limit never binds in the delivered run: see §3). Each subset
product $M$ is tested for the Carmichael condition and for
$M\equiv a_p\pmod{d_p}$; both, neither, and each singly are counted
separately (the funnel in §5). Every counted composite $M$ is
re-verified directly: $\mathrm{pow}(4,p,q)=k\bmod q$ per prime factor,
Carmichael/congruence/squarefree/coprime by divisibility, and
$\mathrm{pow}(2,\,2pM,\,2pM)=k\bmod(2pM)$ (the defining condition for
$2pM\in A(k)$, $k>0$). In the delivered run this verification loop is
**vacuous**: no $M$ passed both filters, so `verification_at_QMAX`
reports `checked: 0` per $k$ — there was nothing to verify, and no hit
is claimed.

## 3. Results at the corner $(X,Q_{\max})=(10^{6},10^{7})$

All entries [COMPUTED truncated]. $\nu^{\mathrm{comp}}$ by size is
$0$ in every size $2,3,4,5$ and every $k$; the Carmichael-subset count
(before the congruence filter) is likewise $0$ throughout.

| $k$ | adm. $p$ | $\sum\omega_p^{Q}$ | $\mathrm{Main}_Q$ | $\sum\nu_p^Q$ (prime) | $\sum\nu_p^{\mathrm{comp},Q}$ | $\sum\nu_p^{\mathrm{tot},Q}$ |
|---|---|---|---|---|---|---|
| 36 | 31,267 | 14,922 | 5.206 | 2 | 0 | 2 |
| 18 | 15,296 | 3,664 | 1.486 | 1 | 0 | 1 |
| 10 | 17,139 | 4,088 | 1.891 | 1 | 0 | 1 |
| 6  | 17,584 | 4,146 | 1.901 | 1 | 0 | 1 |

$\mathrm{Main}_Q=\sum_p\omega_p^Q/\varphi(d_p)$; totals over the four
$k$: 81,286 admissible $p$, $\sum\omega_p^Q=26{,}820$,
$\sum\nu_p^Q=5$, $\sum\nu_p^{\mathrm{comp},Q}=0$.

| $k$ | enumerated subsets ($\ge2$) | size 2 | size 3 | size 4 | size 5 | Carmichael subsets | mod-only subsets ($\ge2$) | $p$ with $\omega^Q\ge2$ | $p$ with $\omega^Q\ge3$ | $p$ with comp. hit | new $p$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 36 | 4,922 | 3,973 | 807 | 129 | 13 | 0 | 4 | 2,694 | 498 | 0 | 0 |
| 18 | 522 | 486 | 35 | 1 | 0 | 0 | 0 | 419 | 32 | 0 | 0 |
| 10 | 597 | 545 | 50 | 2 | 0 | 0 | 1 | 451 | 44 | 0 | 0 |
| 6  | 675 | 599 | 70 | 6 | 0 | 0 | 1 | 477 | 52 | 0 | 0 |
| all | 6,716 | 5,603 | 962 | 138 | 13 | 0 | 6 | 4,041 | 626 | 0 | 0 |

$\omega_p^{Q_{\max}}$ histograms ($p$-counts by $\omega$ value):
$k{=}36$: $\{0{:}19627,\ 1{:}8946,\ 2{:}2196,\ 3{:}421,\ 4{:}64,\ 5{:}13\}$;
$k{=}18$: $\{0{:}12084,\ 1{:}2793,\ 2{:}387,\ 3{:}31,\ 4{:}1\}$;
$k{=}10$: $\{0{:}13548,\ 1{:}3140,\ 2{:}407,\ 3{:}42,\ 4{:}2\}$;
$k{=}6$: $\{0{:}13973,\ 1{:}3134,\ 2{:}425,\ 3{:}46,\ 4{:}6\}$.
Hence $\max_p\omega_p^{Q_{\max}}=5$ overall, the size limit (5 for
$\omega\le10$) never binds, no $p$ is size-truncated at any stage
(`n_p_size_truncated` $=0$ in every grid cell), and the most subsets
enumerated for a single $p$ is $26$ ($\omega=5$: $10+10+5+1$).
Of the 6,716 enumerated subsets, 1,113 have size $\ge3$ (the only
sizes that can satisfy Carmichael); **none** satisfies the Carmichael
condition. There are therefore no composite-hit examples $(p,M)$ to
list — the smallest-example lists in the JSON are empty — and no
Carmichael-only near misses either (0 stored).

Prime-hit baseline (for comparison; the only $M$ giving elements of
$A(k)$ found in this box, each directly checkable from the JSON fields
via $\mathrm{pow}(2,2pq,2pq)=k\bmod 2pq$): [COMPUTED truncated]

| $k$ | $p$ | $q$ | $d_p$ | $a_p$ | $2pq$ |
|---|---|---|---|---|---|
| 36 | 11 | 79 | 5 | 4 | 1,738 |
| 36 | 47 | 227 | 23 | 20 | 21,338 |
| 18 | 137 | 191 | 34 | 21 | 52,334 |
| 10 | 13 | 641 | 6 | 5 | 16,666 |
| 6 | 211 | 15,667 | 105 | 22 | 6,611,474 |

Composite supply adds nothing to these five: $\nu^{\mathrm{tot}}$
equals $\nu^{\mathrm{prime}}$ for every $k$.

## 4. Growth in $X$ and in $Q$

At $Q_{\max}=10^{7}$, $\sum_p\nu_p^{\mathrm{comp},Q}(X)=0$ and the
Carmichael-subset count is $0$ at **every** checkpoint for every $k$,
while the enumerated-subset count and the number of $p$ with
$\omega_p^Q\ge3$ grow steadily [COMPUTED truncated]:

| $X$ | $\log\log X$ | enum. $k{=}36$ | enum. $k{=}18$ | enum. $k{=}10$ | enum. $k{=}6$ | comp. (all $k$) | Carmichael (all $k$) |
|---|---|---|---|---|---|---|---|
| $10^{3}$ | 1.933 | 144 | 12 | 20 | 25 | 0 | 0 |
| $10^{4}$ | 2.220 | 641 | 47 | 67 | 95 | 0 | 0 |
| $5\cdot10^{4}$ | 2.381 | 1,442 | 131 | 170 | 226 | 0 | 0 |
| $10^{5}$ | 2.444 | 1,980 | 175 | 225 | 304 | 0 | 0 |
| $2\cdot10^{5}$ | 2.502 | 2,691 | 271 | 322 | 395 | 0 | 0 |
| $5\cdot10^{5}$ | 2.574 | 3,818 | 411 | 471 | 564 | 0 | 0 |
| $10^{6}$ | 2.626 | 4,922 | 522 | 597 | 675 | 0 | 0 |

So $\sum_p\nu_p^{\mathrm{comp},Q}(X)\equiv0$ against
$\log\log X$ growing $1.93\to2.63$: the trend is flat zero,
$\mathrm{comp}/\log\log X=0$ at every checkpoint (the JSON grid carries
`comp_over_loglog_X` explicitly). Growth is visible only in the
*inputs* (e.g. $k{=}36$: $p$ with $\omega^{Q_{\max}}\ge3$ grows
$15\to498$; $\sum\omega_p^{Q_{\max}}$ grows $115\to14{,}922$), never in
the Carmichael filter output.

In $Q$ at $X_{\max}$ the same pattern holds at every stage increment
[COMPUTED truncated]; enlarging $Q$ a hundredfold adds thousands of
marked prime divisors but no Carmichael subset and no composite hit:

| $k$ | $\sum\omega_p^Q$: $Q=10^{5}\to10^{6}\to10^{7}$ | $\Delta$comp $10^{5}\!\to\!10^{6}$ | $\Delta$comp $10^{6}\!\to\!10^{7}$ | $\Delta$Carmichael (both steps) | $\Delta$new $p$ |
|---|---|---|---|---|---|
| 36 | $775\to5{,}354\to14{,}922$ | 0 | 0 | 0, 0 | 0 |
| 18 | $210\to1{,}303\to3{,}664$ | 0 | 0 | 0, 0 | 0 |
| 10 | $218\to1{,}491\to4{,}088$ | 0 | 0 | 0, 0 | 0 |
| 6  | $249\to1{,}492\to4{,}146$ | 0 | 0 | 0, 0 | 0 |

(Fixed-$Q$ readings saturate once $X\ge Q$ — e.g. enumerated subsets at
$Q=10^{5}$ freeze for $X\ge10^{5}$ — so the $Q$-stage increments and
the corner are the informative comparisons; full $X\times Q$ grids are
in the JSON.) Prime hits are equally $Q$-stable here: the five prime
hits above already appear at $Q=10^{5}$.

## 5. Comparison scales: the Carmichael filter is binding

At the corner [COMPUTED truncated]:

| $k$ | $\sum_p 2^{\omega_p^Q}/\varphi(d_p)$ | $\sum_p (2^{\omega_p^Q}-1-\omega_p^Q)/\varphi(d_p)$ | $\sum_p \#\{\text{Carmichael subsets}\}/\varphi(d_p)$ | observed $\sum\nu_p^{\mathrm{comp},Q}$ |
|---|---|---|---|---|
| 36 | 13.319 | 4.855 | 0.0 | 0 |
| 18 | 3.693 | 0.545 | 0.0 | 0 |
| 10 | 5.440 | 0.891 | 0.0 | 0 |
| 6 | 4.745 | 1.230 | 0.0 | 0 |
| all | 27.197 | 7.521 | 0.0 | 0 |

Reading of the scales. If the congruence $M\equiv a_p\pmod{d_p}$ were
the only filter (heuristic probability $1/\varphi(d_p)$ for a unit
product $M$), the expected number of size-$\ge2$ hits would be the
second column's scale, $\approx7.5$ in total; the observed number of
mod-satisfying size-$\ge2$ subsets is $6$ ($k{=}36$: 4; $k{=}10$: 1;
$k{=}6$: 1; $k{=}18$: 0) — consistent with that heuristic. The
Carmichael condition, however, eliminates **every** subset: 0 of the
6,716 enumerated subsets (0 of 1,113 of size $\ge3$; size 2 impossible
by §1) satisfy $r-1\mid M-1$ for all $r\mid M$. Hence the
Carmichael-adjusted scale is identically $0$ and the observed
composite count is $0$, i.e. a factor $0/27.2$ (resp. $0/7.5$) against
the scales that ignore the Carmichael condition. The $2^{\omega}/\varphi$
scale quoted in the task ($27.2$ total at the corner) therefore
overstates composite supply by ignoring Korselt rigidity: at each
$p$, a composite hit needs $\ge3$ prime divisors of $4^{p}-k$
simultaneously linked by $r-1\mid M-1$ (a rigid divisibility web
among the factors, cf. the scarcity of Carmichael numbers) *and* the
congruence class — the joint condition is far more restrictive than
either filter alone.

## 6. Cross-validation and verification

All of the following are recorded in the JSON `run_info`; the run
exited with code $0$ and $0$ inconsistencies after the final edit.

- **Phase 20 admissibility.** For $k\in\{36,18,10\}$, admissible counts
  match `research/phase20/computational/phase20_reciprocal_attack.json`
  exactly and $S(X)=\sum1/\varphi(d_p)$ matches with max abs. diff.
  $0.0$ at every Phase 20 checkpoint $X\le10^{6}$ (final counts
  31,267 / 15,296 / 17,139). Phase 20 has no $a{=}4,k{=}6$ track (its
  $k{=}-6$ track is a distinct target); for $k=6$ the count at
  $10^{6}$ is 17,584 with $S=1.6137670348673983$, validated by the
  brute check below instead.
- **Independent brute admissibility** (orders by direct cycle
  iteration, all $k$): exact match with the sieve for all
  $p\le2000$ (counts 123, 60, 72, 61 for $k=36,18,10,6$).
- **Marking-sieve cross-check.** For every admissible $p\le500$
  (93 pairs over the four $k$), the sieve hit list over odd primes
  $q\le10^{6}$ equals the direct list
  $[q:\mathrm{pow}(4,p,q)\equiv k\pmod q]$: 0 mismatches.
- **Hit soundness.** All 220,524 marking hits ($p\le10^{6}$,
  $q\le10^{7}$) re-verified by $\mathrm{pow}(4,p,q)=k\bmod q$:
  0 mismatches. DLP stats: 664,578 primes processed, 505,420 with a
  solution, 1,084,698 solution pairs, largest $q$ with a hit
  9,999,469.
- **Composite-hit verification.** Implemented for every counted $M$
  (per-factor $\mathrm{pow}(4,p,q)$, Carmichael, congruence,
  squarefree, coprime, and $\mathrm{pow}(2,2pM,2pM)=k\bmod2pM$), but
  vacuous here: 0 counted $M$, 0 checks, 0 failures per $k$.

Runtime of the delivered run: 254.3 s (limit 15 min), standard library
only.

## 7. Caveats: truncation and scope

- **Lower-bound direction.** $\nu_p^{\mathrm{comp},Q}\le\nu_p^{\mathrm{comp,true}}$
  termwise: products using a prime divisor $q>Q$ are missing from
  $B_Q(p)$ and can only add qualifying $M$. Likewise
  $\omega_p^Q\le\omega_p$, $\nu_p^Q\le\nu_p$. Every count here is a
  lower bound [COMPUTED truncated]; in particular the zeros do not
  prove that true composite hits do not exist beyond the box
  ($q>10^{7}$, or $p>10^{6}$, or subsets using such $q$).
- **“New p” is at the same $Q$.** $\nu_p^{\mathrm{comp},Q}>0$ with
  $\nu_p^Q=0$ does not exclude a (true) prime hit at the same $p$ via
  some $q>Q$; the true-new-$p$ count is $\le$ the truncated-new-$p$
  count. (Here both are $0$ at every stage.) Any truncated composite
  hit, had one occurred, would nevertheless be a genuine $M$ with
  $2pM\in A(k)$ by direct verification.
- **Scope of $B_Q(p)$.** This census follows the task definition
  ($q>p$, $q\nmid d_p$, the Phase 29 prime-hit universe) and therefore
  does not exhaust the Lean predicate `compHitDivsFour`, which imposes
  no $q>p$ condition. Composite hits all of whose prime factors are
  $\le p$ (only possible for small $p$) are outside this census by
  design.
- **Size limit.** Subsets are capped at size 5 ($\omega\le10$) / 4
  otherwise. In this run $\max\omega_p^Q=5$ at every stage, so the cap
  never binds within $B_Q$; only the $Q$-truncation (and, for the true
  count, factors $>Q$ that could form larger subsets) can add hits.

## 8. Verdict

Does composite supply produce hits at $p$ where prime $\nu_p=0$?
**No — not in this box.** At the corner and at every checkpoint and
$Q$-stage: $\sum_p\nu_p^{\mathrm{comp},Q}=0$, $\#\{p:\nu_p^{\mathrm{comp},Q}>0\}=0$,
and the number of new $p$ is $0$ for each of $k\in\{36,18,10,6\}$
[COMPUTED truncated]. The trend against $\log\log X$ is identically
flat zero while $\log\log X$ grows $1.93\to2.63$ and while the
candidate pool (enumerated subsets, $p$ with $\omega_p^Q\ge3$) grows
by more than an order of magnitude. The obstruction is not the
congruence filter (6 mod-satisfying subsets vs $\approx7.5$ on the
$1/\varphi$ scale) but the Carmichael/Korselt condition, which no
enumerated subset of $B_Q(p)$ satisfies. Within the searched box,
composite $M$ therefore provide **no supply beyond the five prime hits**
(§3), and the Phase 13 composite mechanism, while valid, is not
observed to enlarge the hit set at any admissible $p\le10^{6}$ with
factors $q\le10^{7}$ in the Phase 29 universe. Extending the box in
$Q$ (which adds prime divisors rapidly: $\Delta\sum\omega_p^Q$ of
$+9{,}568$ for $k{=}36$ in the last stage alone) still adds no
Carmichael subset; any future composite hit must come from $q>10^{7}$
factors or $p>10^{6}$, i.e. outside this census.

## 9. Reproducibility

```
python research/phase36/computational/phase36_comp.py
```

Defaults ($k\in\{36,18,10,6\}$, $X_{\max}=10^{6}$, $Q_{\max}=10^{7}$,
cross-check $p\le500$, $q\le10^{6}$) reproduce
`research/phase36/computational/phase36_comp.json` (exit code 0,
254.3 s on the run machine). Smaller staged runs, e.g.
`--xmax 100000 --qmax 1000000`, give the same zero composite counts.
