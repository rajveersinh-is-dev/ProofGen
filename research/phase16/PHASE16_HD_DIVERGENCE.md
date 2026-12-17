# Phase 16 (S2) — HD′ Divergence Computation (base 4, even k)

**Status: computational evidence only.** This note reports a finite computation to
$X=200\,000$ for $k\in\{18,36,10,-30,-6\}$. It does **not** prove HD′,
$\mathrm{Main}(X)\to\infty$, $\sum 1/\phi(d_p)=\infty$, or infinitude for any $k$;
it also does not address the HD′ error bound (no character sums were computed).
No Lean file was edited by S2.

Deliverables (the only files S2 saves):

- `research/phase16/computational/phase16_hd_divergence.py`
- `research/phase16/computational/phase16_hd_divergence.json`
- `research/phase16/PHASE16_HD_DIVERGENCE.md` (this file)

## 1. Definitions (base 4, matching `Phase15HDBridge`)

For fixed even $k$ and prime $p$:

- $P_k=\{p\text{ prime},\ p>2,\ p\nmid k,\ \operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}$,
- $d_p=\operatorname{ord}_p(4)$,
- $a_p\in[0,d_p)$ the unique $a$ with $4^a\equiv k\pmod p$,
- $N_p=4^p-k$,
- $\omega(p)=\#\{q\text{ prime}:q\mid N_p,\ q>p,\ q\nmid d_p\}$ (reduced count),
- $\nu(p)=\#\{q\text{ as above}:q\equiv a_p\pmod{d_p}\}$,
- $\mathrm{Main}(X)=\sum_{p\in P_k,\,p\le X}\omega(p)/\phi(d_p)$,
- $S(X)=\sum_{p\in P_k,\,p\le X}1/\phi(d_p)$ (all-ones proxy).

## 2. Method

**Admissible set.** For every prime $p\le200\,000$, $p-1$ is factored by trial
division, $\operatorname{ord}_p(4)$ and $\operatorname{ord}_p(k)$ are computed
from that factorization, and $a_p$ is found by baby-step giant-step (BSGS).
Verified in-script: $4^{a_p}\equiv k\pmod p$ and $\gcd(a_p,d_p)=1$ for every
admissible pair.

**Trial divisors $q\le10^6$ (DLP sieve).** For each odd prime $q\le10^6$ and
each $k$, solve $4^a\equiv k\pmod q$ once: direct enumeration of $\langle4\rangle$
when $\operatorname{ord}_q(4)\le4096$, otherwise BSGS with a baby table shared
across the five $k$ (non-membership in $\langle4\rangle$ is first certified by
$k^{d_q}\not\equiv1\pmod q$, $d_q=\operatorname{ord}_q(4)$). If $a$ is the
solution, $q\mid4^p-k\iff p\equiv a\pmod{d_q}$, so all admissible $p\le X$ hit
by $q$ are marked in one arithmetic-progression sweep. This returns exactly the
trial-division hit sets $\{q\le10^6:q\mid N_p\}$ for all admissible $p$,
without dividing a $\sim$400k-bit integer by 78,498 primes per $p$. Every
reported hit is re-verified (`pow(4,p,q)==k%q`, in-script), and the sieve is
cross-checked against direct powmod trial division (§6).

**Exact trial removal, then bounded Pollard–Brent.** The found primes (and 2)
are divided out of $N_p=2^{2p}-k$ exactly, leaving cofactor $\mathrm{rem}$ all
of whose prime factors exceed $10^6$ (or $\mathrm{rem}=1$). Bounded
Pollard–Brent rho + Miller–Rabin is attempted on $\mathrm{rem}$ **only if**
$\mathrm{rem}$ has at most $4096$ bits, with Brent budgets per splitting call
of 40,000 steps (bits $\le1024$), 20,000 ($\le2048$), 8,000 ($\le4096$); the
rng is `random.Random(20261208)` consumed in fixed $(k,p)$ order. (Timing
reason for the bit gate: in CPython one Miller–Rabin base on an 8,000-bit odd
integer took $\approx0.87$s and 2,000 Pollard squarings $\approx0.24$s, so
attempts on the $\sim$400k-bit cofactors at large $p$ are not feasible and in
any case completeness there would require certifying every large prime
factor.)

Miller–Rabin bases (fixed): $n<2^{64}$: $\{2,325,9375,28178,450775,9780504,1795265022\}$
(deterministic); $n<3317044064679887385961981$: first 13 primes $2..41$
(deterministic in that range); larger $n$: first 16 primes $2..53$ (fixed
strong probable-prime test, the Phase-15 convention — **not** a proven
deterministic bound for all larger $n$). Since attempts are gated to
$<2^{4096}$ bits, a "complete" verdict resting on a prime cofactor above the
proven bound rests on those 16 bases; this caveat applies to some of the
32 complete pairs below and is recorded in the JSON parameters.

**Complete vs incomplete (as instructed).** $p$ is *complete* iff
$\mathrm{rem}=1$ or $\mathrm{rem}$ splits completely into Miller–Rabin-certified
primes within the budgets (product accounting re-verified against $N_p$).
Otherwise $p$ is *incomplete*: it is excluded from $\omega,\nu$ and from
$\mathrm{Main}_{\mathrm{complete}}$, but **is** counted in $S(X)$ and in the
trial/lower-bound sums. Reasons are stored per record
(`unsplit_cofactor_after_bounded_pollard` or
`cofactor_bits_exceed_rho_bit_limit`).

**Reported series.**

- $S(X)$: all admissible $p$.
- $\mathrm{Main}_{\mathrm{complete}}(X)$: complete $p$ only — this is the
  instructed $D(X)=\mathrm{Main}(X)$ with incomplete $p$ excluded.
- $\omega_{\mathrm{trial}}(p),\nu_{\mathrm{trial}}(p)$: counts using only
  prime divisors $q\le10^6$; $\mathrm{Main}_{\mathrm{trial\!-\!lower}}$ is
  their sum over all admissible $p$ (a rigorous lower bound for true
  $\mathrm{Main}$, since further prime divisors only add).
- $\mathrm{Main}_{\mathrm{known\!-\!lower}}$: $\omega$ if complete else
  $\omega_{\mathrm{trial}}$ (also a lower bound).
- $\mathrm{Main}_{\mathrm{lower\!-\!bound}}$ (supplementary, stronger):
  $\omega_{\mathrm{lb}}(p)=\omega(p)$ if complete, else
  $\omega_{\mathrm{trial}}(p)+1_{\mathrm{rem}>1}$. The $+1$ is rigorous in
  this run: $\mathrm{rem}>1$ has a prime factor $q>10^6\ge p>d_p$, hence
  $q>p$ and $q\nmid d_p$, so $q$ is counted by true $\omega$ but invisible to
  trial division. Thus $\omega_{\mathrm{lb}}\le\omega$ termwise and
  $\mathrm{Main}_{\mathrm{lower\!-\!bound}}(X)\le\mathrm{true\ Main}(X)$.

## 3. Command, exit code, runtime

Default full run (the run that produced the committed JSON):

```
python -u research\phase16\computational\phase16_hd_divergence.py
EXIT=0
```

Exit code **0**, wall time **109.7 s** (JSON `run_info.runtime_seconds`),
**0 inconsistencies**. In-script trial-sieve cross-check: **117 admissible
pairs with $p\le500$, 0 mismatches** against direct powmod trial division over
all odd $q\le10^6$. Optional flags (`--xmax`, `--trial-limit`,
`--rho-bit-limit`, `--crosscheck-p-max`, `--out`) exist for smoke tests; all
numbers below are from the default run ($X_{\max}=200000$,
trial limit $10^6$, rho bit limit 4096).

## 4. Headline results at $X=200000$

| $k$ | admissible | complete | $S$ | Main_complete | Main_trial_lower | Main_known_lower | Main_lower_bound | last complete $p$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 18 | 3532 | 7 | 1.5441 | 1.2614 | 1.2368 | 1.6510 | 2.4100 | 479 |
| 36 | 7190 | 6 | 3.0128 | 3.0902 | 4.3945 | 5.0854 | 6.9111 | 61 |
| 10 | 3903 | 5 | 2.5367 | 1.0700 | 1.7465 | 1.7934 | 2.7833 | 677 |
| −30 | 3816 | 6 | 1.9694 | 1.7225 | 1.5642 | 2.3440 | 3.3708 | 419 |
| −6 | 4022 | 8 | 2.2420 | 1.8515 | 2.1757 | 2.3997 | 3.2567 | 827 |

Total admissible pairs $=3532+7190+3903+3816+4022=22\,463$, of
which only **32** factor completely within the bounded attempt; the rest are
incomplete (per $k$, incomplete reasons are overwhelmingly
`cofactor_bits_exceed_rho_bit_limit`, with 54–122
`unsplit_cofactor_after_bounded_pollard` per $k$ among small $p$). Full
precision values, all checkpoints, fits, and per-pair records
($p,d_p,a_p,\phi(d_p)$, trial factors, rem bits, complete factors where
available) are in the JSON (11.6 MB).

## 5. Checkpoints

$S(X)$, $\mathrm{Main}_{\mathrm{complete}}(X)$ and the rigorous lower bound
$\mathrm{Main}_{\mathrm{lower\!-\!bound}}(X)$
(full 10-checkpoint tables including trial-lower and counts are in the JSON):

**$k=18$** (adm. counts in last columns):

| X | S | Main_complete | Main_lower_bound | adm | complete |
|---:|---:|---:|---:|---:|---:|
| 100 | 0.6871 | 0.8780 | 0.8780 | 4 | 4 |
| 500 | 0.9251 | 1.2614 | 1.5323 | 18 | 7 |
| 1000 | 1.0270 | 1.2614 | 1.6903 | 35 | 7 |
| 2000 | 1.0910 | 1.2614 | 1.8147 | 60 | 7 |
| 5000 | 1.1926 | 1.2614 | 1.9694 | 132 | 7 |
| 10000 | 1.2766 | 1.2614 | 2.0724 | 242 | 7 |
| 20000 | 1.3437 | 1.2614 | 2.1633 | 440 | 7 |
| 50000 | 1.4244 | 1.2614 | 2.2666 | 1009 | 7 |
| 100000 | 1.4876 | 1.2614 | 2.3453 | 1883 | 7 |
| 200000 | 1.5441 | 1.2614 | 2.4100 | 3532 | 7 |

**$k=36$:**

| X | S | Main_complete | Main_lower_bound | adm | complete |
|---:|---:|---:|---:|---:|---:|
| 100 | 1.3812 | 3.0902 | 3.7675 | 11 | 6 |
| 500 | 1.7608 | 3.0902 | 4.5765 | 37 | 6 |
| 1000 | 1.9454 | 3.0902 | 5.0644 | 70 | 6 |
| 2000 | 2.1070 | 3.0902 | 5.4097 | 123 | 6 |
| 5000 | 2.3144 | 3.0902 | 5.8019 | 270 | 6 |
| 10000 | 2.4700 | 3.0902 | 6.0972 | 495 | 6 |
| 20000 | 2.6181 | 3.0902 | 6.3425 | 901 | 6 |
| 50000 | 2.7727 | 3.0902 | 6.5832 | 2041 | 6 |
| 100000 | 2.8963 | 3.0902 | 6.7542 | 3819 | 6 |
| 200000 | 3.0128 | 3.0902 | 6.9111 | 7190 | 6 |

**$k=10$:**

| X | S | Main_complete | Main_lower_bound | adm | complete |
|---:|---:|---:|---:|---:|---:|
| 100 | 1.6167 | 1.0000 | 1.2833 | 5 | 2 |
| 500 | 1.7818 | 1.0571 | 1.5639 | 19 | 4 |
| 1000 | 1.9574 | 1.0700 | 1.9861 | 39 | 5 |
| 2000 | 2.0625 | 1.0700 | 2.1366 | 72 | 5 |
| 5000 | 2.1642 | 1.0700 | 2.3059 | 150 | 5 |
| 10000 | 2.2472 | 1.0700 | 2.4198 | 290 | 5 |
| 20000 | 2.3123 | 1.0700 | 2.5102 | 503 | 5 |
| 50000 | 2.4038 | 1.0700 | 2.6261 | 1124 | 5 |
| 100000 | 2.4634 | 1.0700 | 2.6987 | 2086 | 5 |
| 200000 | 2.5367 | 1.0700 | 2.7833 | 3903 | 5 |

**$k=-30$:**

| X | S | Main_complete | Main_lower_bound | adm | complete |
|---:|---:|---:|---:|---:|---:|
| 100 | 0.9728 | 1.7114 | 1.7828 | 6 | 5 |
| 500 | 1.3304 | 1.7225 | 2.4362 | 19 | 6 |
| 1000 | 1.4500 | 1.7225 | 2.6391 | 39 | 6 |
| 2000 | 1.5037 | 1.7225 | 2.7304 | 64 | 6 |
| 5000 | 1.5990 | 1.7225 | 2.8831 | 142 | 6 |
| 10000 | 1.6801 | 1.7225 | 3.0156 | 260 | 6 |
| 20000 | 1.7670 | 1.7225 | 3.1236 | 483 | 6 |
| 50000 | 1.8475 | 1.7225 | 3.2274 | 1079 | 6 |
| 100000 | 1.9148 | 1.7225 | 3.3085 | 2063 | 6 |
| 200000 | 1.9694 | 1.7225 | 3.3708 | 3816 | 6 |

**$k=-6$:**

| X | S | Main_complete | Main_lower_bound | adm | complete |
|---:|---:|---:|---:|---:|---:|
| 100 | 1.3524 | 1.6905 | 1.7655 | 5 | 4 |
| 500 | 1.6031 | 1.8428 | 2.2038 | 24 | 7 |
| 1000 | 1.7117 | 1.8515 | 2.4732 | 39 | 8 |
| 2000 | 1.8110 | 1.8515 | 2.6575 | 75 | 8 |
| 5000 | 1.8951 | 1.8515 | 2.7921 | 146 | 8 |
| 10000 | 1.9746 | 1.8515 | 2.9180 | 276 | 8 |
| 20000 | 2.0359 | 1.8515 | 3.0040 | 488 | 8 |
| 50000 | 2.1238 | 1.8515 | 3.1150 | 1142 | 8 |
| 100000 | 2.1821 | 1.8515 | 3.1877 | 2129 | 8 |
| 200000 | 2.2420 | 1.8515 | 3.2567 | 4022 | 8 |

## 6. ω-zero and ν-hit frequencies (at X = 200000)

**ω = 0 frequency.** Three different quantities must not be conflated:

| $k$ | true ω=0 among complete only | ω_trial=0 among all adm. | ω_lb=0 among all adm. (upper bound on true ω=0 freq.) |
|---:|---:|---:|---:|
| 18 | 0/7 = 0.000 | 0.7961 | 0/3532 = 0 |
| 36 | 0/6 = 0.000 | 0.6599 | 0/7190 = 0 |
| 10 | 1/5 = 0.200 (p=3) | 0.7989 | 1/3903 ≈ 0.0003 (p=3) |
| −30 | 0/6 = 0.000 | 0.8066 | 0/3816 = 0 |
| −6 | 0/8 = 0.000 | 0.8033 | 0/4022 = 0 |

Reading: $\omega_{\mathrm{trial}}=0$ is common ($\approx$66–81%, rising to
$\approx$72–85% in the last bucket $50\,000<p\le200\,000$) because the trial
window $(p,10^6]$ catches few prime divisors at large $p$ — it does **not**
mean $\omega=0$. Since $\omega_{\mathrm{lb}}\le\omega$ and
$\omega_{\mathrm{lb}}\ge1$ for every admissible $p\le200\,000$ except $k=10,p=3$
(verified complete: $4^3-10=54$, $\omega=0$), the true $\omega=0$ frequency
over admissible $p\le200\,000$ is **0** for $k\in\{18,36,-30,-6\}$ and
$1/3903$ for $k=10$ (finite-range statement only; it proves nothing about
infinitely many larger $p$, where $\mathrm{rem}=1$, i.e. $10^6$-smooth
$N_p$, is not excluded by this computation). The complete-only column is
based on 5–8 small-$p$ records per $k$ and is heavily biased; do not read it
as an estimate over all admissible $p$.

**ν-hit frequency.** Trial-visible hits ($\nu_{\mathrm{trial}}>0$, all
admissible $p$) are extremely rare — 7 hits in total across the five $k$,
all at tiny $p$:

| $k$ | trial ν-hits (count/freq., sum) | trial hit locations | true ν-hits among complete (count/freq., sum) |
|---:|---:|---|---|
| 18 | 1 / 0.00028 (Σ=1) | (137, q=191) | 1/7 = 0.143 (Σ=1) |
| 36 | 2 / 0.00028 (Σ=2) | (11, 79), (47, 227) | 3/6 = 0.500 (Σ=3; incl. p=61, q>10^6) |
| 10 | 1 / 0.00026 (Σ=1) | (13, 641) | 1/5 = 0.200 (Σ=1) |
| −30 | 2 / 0.00052 (Σ=2) | (23, 79), (79, 179) | 2/6 = 0.333 (Σ=2) |
| −6 | 1 / 0.00025 (Σ=1) | (5, 103) | 1/8 = 0.125 (Σ=1) |

Trial $\nu_{\mathrm{trial}}=0$ for incomplete $p$ is inconclusive (a hit with
$q>10^6$ would be missed; the $k=36,p=61$ complete hit is exactly such a
case). No $\nu$ lower-bound improvement analogous to $\omega_{\mathrm{lb}}$
is available, because the residue class of the large prime factors of
$\mathrm{rem}$ modulo $d_p$ is unknown without factoring $\mathrm{rem}$.

Average $\omega_{\mathrm{trial}}$ by bucket (for context; trial visibility
decays as the window $(p,10^6]$ shrinks in the
$\sum_{p<q\le10^6}1/q$ sense):

| $k$ | ≤100 | 100–1000 | 1000–10000 | 10000–50000 | 50000–200000 |
|---:|---:|---:|---:|---:|---:|
| 18 | 1.000 | 0.742 | 0.440 | 0.326 | 0.173 |
| 36 | 2.182 | 1.305 | 0.962 | 0.589 | 0.332 |
| 10 | 1.200 | 0.912 | 0.422 | 0.307 | 0.179 |
| −30 | 1.167 | 0.606 | 0.525 | 0.305 | 0.168 |
| −6 | 1.600 | 0.735 | 0.544 | 0.292 | 0.171 |

## 7. Does Main growth look log-log-like?

Least-squares fits over checkpoints $X\ge1000$ (stored in the JSON;
$\log\log X$ ranges only over $[1.93,\,2.50]$ on $1000\le X\le200000$, so
$\log X$ fits are also high-$R^2$ and the two shapes are barely
distinguishable on this range):

| series | vs $\log\log X$: slope ($R^2$) by $k$ | vs $\log X$: slope ($R^2$) |
|---|---|---|
| $S(X)$ | 18: 0.926 (.9978); 36: 1.886 (.9995); 10: 0.997 (.9991); −30: 0.947 (.9934); −6: 0.920 (.9987) | slopes 0.098–0.202, $R^2$ .995–.997 (−30: $\log$ fit marginally better) |
| Main_lower_bound | 18: 1.269 (.9992); 36: 3.262 (.9961); 10: 1.383 (.9980); −30: 1.336 (.9966); −6: 1.348 (.9948) | slopes 0.135–0.347, $R^2$ .979–.989 |
| Main_trial_lower | 18: 0.343 (.9606); 36: 1.376 (.9743); 10: 0.386 (.9669); −30: 0.390 (.9657); −6: 0.428 (.9444) | $R^2$ .903–.943 |
| Main_complete | **constant for $X\ge1000$** (fit slope undefined/None in JSON) | constant |

Assessment, series by series:

1. **$S(X)$ looks log-log-like** on the computed range (slopes
   $\approx0.92$–$1.89$; $k=36$ has about twice the admissible count and
   twice the slope). Increments are decreasing (last doubling
   $100000\to200000$ adds 0.055–0.117). This is consistent with, but does not
   prove, divergence of $\sum_{P_k}1/\phi(d_p)$; a $\log X$ fit is nearly as
   good on this short $\log\log$ range.
2. **$\mathrm{Main}_{\mathrm{complete}}(X)$ does not grow at all after
   $X\le1000$** (last complete $p$: 61–827 by $k$). This is a truncation
   artifact — 99.8–99.9% of admissible $p$ are incomplete at $X=200000$ —
   and must not be read as evidence that true $\mathrm{Main}$ converges.
   With the instructed exclusion rule, the observable complete-only series
   simply stops receiving terms.
3. **The rigorous lower bound $\mathrm{Main}_{\mathrm{lower\!-\!bound}}(X)$
   does look log-log-like** (slopes 1.27–3.26, $R^2\ge0.995$ vs $\log\log X$,
   better than vs $\log X$) and is still strictly increasing at
   $X=200000$ (last-doubling increments 0.062–0.157). Since true
   $\mathrm{Main}\ge\mathrm{Main}_{\mathrm{lower\!-\!bound}}$, the true main
   term at $200000$ is at least 2.41 / 6.91 / 2.78 / 3.37 / 3.26 for
   $k=18/36/10/-30/-6$, and its computed lower envelope grows slowly.
   Two extrapolation warnings: (a) $\mathrm{Main}_{\mathrm{trial\!-\!lower}}$
   alone must saturate by construction as $p\to10^6$ (the trial window
   $(p,10^6]$ empties), so its log-log fit is a transient window effect; the
   $+1$-cofactor term in the lower bound is what keeps
   $\mathrm{Main}_{\mathrm{lower\!-\!bound}}$ tracking $S(X)$ here, and the
   script's $+1$ argument is only valid while $10^6\ge p$; (b) true
   $\omega(p)$ includes prime factors $>10^6$ that are entirely missed
   beyond the single guaranteed $+1$, so true $\mathrm{Main}$ growth is
   presumably somewhat faster than the lower bound — the size of the gap is
   not computed within the allowed factorization bounds.

**Bottom line for HD′(i).** The computation is *consistent with* slow,
log-log-like divergence: $S(X)$ fits $\log\log X$ closely, every admissible
$p\le200000$ (bar $k=10,p=3$) provably has $\omega(p)\ge1$ via the
cofactor argument, and a rigorous lower bound for $\mathrm{Main}(X)$ is
still increasing at $X=200000$. It does not prove $\mathrm{Main}(X)\to\infty$
(finite range; fits over $\log\log X\in[1.93,2.50]$ cannot distinguish
$\log\log$ from $\log$ growth, and neither divergence of $S$ nor
$\mathrm{rem}>1$ eventually is established), and the instructed
complete-only $\mathrm{Main}_{\mathrm{complete}}$ freezes purely from
incompleteness. HD′(ii) (error $\le\frac12$Main) was not tested.

## 8. Verification performed

- In-script: $a_p$ verification and $\gcd(a_p,d_p)=1$ for all admissible
  pairs; every trial hit re-verified by `pow(4,p,q)`; every complete
  factorization re-multiplied against $N_p$; trial-sieve cross-check vs
  direct powmod trial division on 117 pairs ($p\le500$), 0 mismatches;
  global inconsistency count 0, exit code 0.
- Independent re-check (throwaway scripts outside the repo, not saved):
  admissible lists recomputed from scratch for all five $k$ (matched);
  $a_p,d_p,\gcd$ re-checked for all 22,463 records; all checkpoint sums
  recomputed from records (matched); trial-factor exponents verified modulo
  $q^{e+1}$ on a 150-record sample; complete-factor products verified;
  direct trial-hit sets recomputed for 59 sampled admissible $p\le2000$
  (every 7th), 0 failures; $\phi(d_p)$ verified by direct coprime counting
  on 100 sampled records, 0 failures.

## 9. Caveats

1. Completeness requires factoring a cofactor within a 4096-bit gate and
   Brent budgets; “incomplete” means *not factored within those bounds*,
   not “hard in principle”. The complete subset (32 pairs, $p\le827$) is
   tiny and small-$p$-biased.
2. Prime cofactors above $2^{64}$ and beyond
   $3\,317\,044\,064\,679\,887\,385\,961\,981$ are certified only by the
   fixed first-16-prime-base Miller–Rabin test (§2).
3. $\nu$ statistics for incomplete $p$ are trial-visible only; absence of a
   trial hit is not evidence of $\nu(p)=0$.
4. All growth statements are fit descriptions on $X\le200000$, not
   asymptotic claims.
