# Phase 45 (S2) — Isolation Data: $\psi_K(x)=\varphi(n)\,\theta_{\mathrm{split}}(x)+E(x)$ for $K=\mathbb{Q}(\zeta_n)$, $n\le 12$, $x\le 10^6$

**Status.** Research computation only. No Lean files were edited, and
nothing here is a Lean proof. This file *numerically validates* the
cyclotomic isolation identity on the six conductors
$n\in\{3,4,5,6,8,12\}$ up to $x=10^6$ by computing $\psi_K(x)$ exactly
(in floating-point summation of exactly determined integer splitting
data) from the prime-ideal factorisation data.

**Deliverables.**

- `research/phase45/computational/phase45_isolation.py` (stdlib only)
- `research/phase45/computational/phase45_isolation.json` (full per-checkpoint tables)
- `research/phase45/PHASE45_ISOLATION_DATA.md` (this file)

**Reproduction.** From the repo root:

`python research\phase45\computational\phase45_isolation.py`

(last recorded run: 0.638 s, Python 3.15.2; see `timings_seconds` in the
JSON. The script rewrites `phase45_isolation.json` next to itself.)

## 0. Verdict

> **[isolation error $O(\sqrt{x}\log x)$ confirmed numerically]**
>
> For every $n\in\{3,4,5,6,8,12\}$: $\psi_K(x)/x\to1$ at the checkpoints
> (within $0.13\%$ of $1$ at $x=10^6$); $\theta_{\mathrm{split}}(x)/x$ and
> $\pi_{\mathrm{split}}(x)/\pi(x)$ match the Dirichlet target
> $1/\varphi(n)$ to within $0.5\%$ relative at $x=10^6$; and the
> normalised isolation error $E(x)/(\sqrt{x}\log x)$ is bounded
> ($\le 0.4125$ at every checkpoint $x\ge10^4$, all $n$), decreases from
> $x=10^3$ to $x=10^6$ for every $n$, and the empirical log-log slope of
> $E$ between $10^4$ and $10^6$ lies in $[0.502,0.520]$ — consistent with
> $E(x)=\Theta(\sqrt{x})$ up to the slowly varying factors, hence
> certainly $O(\sqrt{x}\log x)$ on the computed range. No anomalies
> against the criteria fixed in the script (§4).
>
> Caveats (none is a failure; §5): (1) the task's "$\theta_{\mathrm{split}}/x\to1/n$"
> must be read with its own "$n=\varphi(n)$" convention — i.e.
> $1/\varphi(n_{\mathrm{cyc}})$, §1; (2) this is evidence at $x\le10^6$,
> not a proof of the bound; (3) $\mathbb{Q}(\zeta_3)=\mathbb{Q}(\zeta_6)$,
> so $n=3,6$ are one field; (4) at $x=100$ two norms rise into $x=10^3$
> (§3) — small-$x$ fluctuation, $\le0.59$ anyway.

## 1. Notation and definitions

The conductor is written $n$ below ($\varphi=\varphi(n)$); the script
uses `n_cyc` for $n$ and `phi` for $\varphi(n)$. The task states the
isolation identity as "$\psi_K(x)=n\cdot\theta_{\mathrm{split}}(x)+E(x)$,
$n=\varphi(n)$" and the density checks as "$\theta_{\mathrm{split}}(x)/x\to1/n$,
$\pi_{\mathrm{split}}(x)/\pi(x)\to1/n$". With a single letter $n$ these
two conventions clash; the second must use the same $n=\varphi(n)$,
i.e. the targets are $1/\varphi(n)$ (for $n=5$: $1/4$, not $1/5$ —
Dirichlet's theorem on $p\equiv1\pmod n$). The script implements
$\psi_K=\varphi(n)\,\theta_{\mathrm{split}}+E$ and targets
$1/\varphi(n)$ throughout.

For $K=\mathbb{Q}(\zeta_n)$, $\varphi=[K:\mathbb{Q}]$:

$$
\psi_K(x)=\sum_{\mathfrak p}\sum_{\substack{e\ge1\\ N\mathfrak p^{\,e}\le x}}\log N\mathfrak p,
\qquad
\theta_{\mathrm{split}}(x)=\sum_{\substack{p\le x\\ p\ \mathrm{split\ in\ }K}}\log p,
\qquad
E(x)=\psi_K(x)-\varphi\,\theta_{\mathrm{split}}(x).
$$

Splitting of a rational prime $p$:

- $p\nmid n$: $f=\operatorname{ord}_n(p)$, $g=\varphi/f$ prime ideals
  above $p$, each of norm $p^f$, ramification index $e=1$. Split
  $\iff f=1\iff p\equiv1\pmod n$.
- $p\mid n$: computed by direct factorisation of $\Phi_n\bmod p$ over
  $\mathbb{F}_p$ (§2.2): the distinct irreducible factor degrees are all
  $f$, there are $g$ of them, and the common multiplicity is $e$, with
  $efg=\varphi$. "Ramified contribution" below means the total
  contribution of primes $p\mid n$ (the conductor sense, as in Phase 44);
  for $n=6$, $p=2$ has $e=1$ in the field $\mathbb{Q}(\zeta_6)=\mathbb{Q}(\zeta_3)$
  but is still counted there. Excluding all $p\mid n$ terms gives
  $\psi_K'(x)$; then $E'(x)=\psi_K'(x)-\varphi\theta_{\mathrm{split}}(x)=E(x)-R(x)$
  where $R(x)$ is the $p\mid n$ contribution.

Per rational prime the contribution to $\psi_K$ is
$g\sum_{p^{fe}\le x} f\log p$. Grouping by (split / nonsplit /
ramified) $\times$ ($e=1$ / $e\ge2$) gives the *exact* decomposition
(recorded at every checkpoint and asserted in the script):

$$
\psi_K=\underbrace{\varphi\,\theta_{\mathrm{split}}}_{\text{split},\,e=1}
+\underbrace{E_{\text{split},\ge2}+E_{\text{nonsplit},1}
+E_{\text{nonsplit},\ge2}+R}_{\displaystyle E(x)\ \ge\ 0}.
$$

In particular $E(x)\ge0$ always (every piece is a sum of nonnegative
terms), which the data confirm. Sizes explain the $\sqrt{x}$ scale:
nonsplit $e=1$ primes satisfy $p^f\le x$ with $f\ge2$, so $p\le\sqrt{x}$;
split $e\ge2$ primes satisfy $p^2\le x$. The $p\mid n$ contribution obeys
the crude termwise bound used in §3,

$$
R(x)\;\le\;\varphi\log x\cdot\#\{p:p\mid n\},
$$

because per prime each ideal power weighs $gf\log p$ and there are at
most $\log x/(f\log p)$ powers, i.e. at most $g\log x\le\varphi\log x$.

## 2. Method

Stdlib-only Python: bytearray sieve for primes $\le10^6$
($\pi(10^6)=78498$ asserted against known values at every checkpoint),
`math.fsum` summation, natural logarithms.

### 2.1 Cyclotomic polynomials

$\Phi_d$ for $d\in\{1,2,3,4,5,6,8,12\}$ are hard-coded over $\mathbb{Z}$
(JSON: `cyclotomic_polys_Z`) and *verified* by
$\prod_{d\mid n}\Phi_d=x^n-1$ over $\mathbb{Z}$ for each
$n\in\{3,4,5,6,8,12\}$, plus $\deg\Phi_n=\varphi(n)$.

### 2.2 Ramified factorisation of $\Phi_n\bmod p$ (exact)

For each $p\mid n$ ($p\le5$ here, $\deg\Phi_n\le4$) the script factors
$\Phi_n\bmod p$ by trial division: monic divisors are enumerated in
increasing degree over $\mathbb{F}_p$ (the first divisor found is
irreducible), divided out with multiplicity, and the product is
rebuilt and asserted equal to $\Phi_n\bmod p$. The resulting
$(f,g,e)$ is cross-checked against the closed formula
($n=p^an_0$, $p\nmid n_0$: $f=\operatorname{ord}_{n_0}(p)$, $1$ if
$n_0\le2$; $g=\varphi(n_0)/f$; $e=\varphi(n)/(fg)$) — all match.
As an independent spot check the same direct factorisation is run for
every unramified prime $p\le29$ (52 cases): distinct degrees $=[f]*g$
and all multiplicities $1$, everywhere.

| $n$ | $p$ | $\Phi_n\bmod p$ factors (with multiplicity) | $f$ | $g$ | $e$ |
|---|---|---|---|---|---|
| 3 | 3 | $(x+2)^2$ | 1 | 1 | 2 |
| 4 | 2 | $(x+1)^2$ | 1 | 1 | 2 |
| 5 | 5 | $(x+4)^4$ | 1 | 1 | 4 |
| 6 | 2 | $x^2+x+1$ (irreducible) | 2 | 1 | 1 |
| 6 | 3 | $(x+1)^2$ | 1 | 1 | 2 |
| 8 | 2 | $(x+1)^4$ | 1 | 1 | 4 |
| 12 | 2 | $(x^2+x+1)^2$ | 2 | 1 | 2 |
| 12 | 3 | $(x^2+1)^2$ | 2 | 1 | 2 |

(coefficients low-to-high in the JSON, e.g. $\Phi_{12}\bmod3=[1,0,2,0,1]$.)

### 2.3 Checks asserted in the script

$\prod_{d\mid n}\Phi_d=x^n-1$; factorisation rebuilds $\Phi_n\bmod p$;
factorisation $(f,g,e)$ = closed formula (ramified and $p\le29$
unramified); $\pi(x)$ known values; split-$e1$ component equals
$\varphi\,\theta_{\mathrm{split}}(x)$; the six components sum to
$\psi_K$ and the four $E$-parts sum to $E$ (relative tolerance $10^{-6}$);
$\psi_K$ and $E$ agree for $n=3,6$ (same field) to $10^{-6}$.

## 3. Results

Checkpoints $x\in\{100,10^3,10^4,10^5,10^6\}$. Full rows (components,
$E$-parts, $\psi_K'$, bounds) are in the JSON under
`per_n.<n>.checkpoints`.

**Normalised isolation error $E(x)/(\sqrt{x}\log x)$:**

| $n$ ($\varphi$) | $10^2$ | $10^3$ | $10^4$ | $10^5$ | $10^6$ |
|---|---|---|---|---|---|
| 3 (2) | 0.3401 | 0.3100 | 0.2204 | 0.1849 | 0.1510 |
| 4 (2) | 0.3401 | 0.3101 | 0.2237 | 0.1853 | 0.1508 |
| 5 (4) | 0.2255 | 0.2973 | 0.2076 | 0.1804 | 0.1457 |
| 6 (2) | 0.3401 | 0.3100 | 0.2204 | 0.1849 | 0.1510 |
| 8 (4) | 0.5900 | 0.5621 | 0.4125 | 0.3518 | 0.2935 |
| 12 (4) | 0.4945 | 0.5288 | 0.4010 | 0.3484 | 0.2930 |

From $10^3$ onward every row is strictly decreasing at the sampled
checkpoints; the maximum over all $x\ge10^4$ is $0.4125$ ($n=8$,
$x=10^4$). (The two rises $100\to10^3$ for $n=5,12$ are small-$x$
fluctuation; the $x=100$ values are all $\le0.59$ regardless.)

**Headline values at $x=10^6$** (rel. dev. = value/target $-1$;
slope = $\Delta\log E/\Delta\log x$ between $10^4$ and $10^6$;
$R$ = ramified $p\mid n$ contribution, bound $=\varphi\log x\cdot\#\{p\mid n\}$):

| $n$ | $\psi_K/x$ | $\theta_{\mathrm{split}}/x$ (target $1/\varphi$) | $\theta$ rel. dev. | $\pi_{\mathrm{split}}/\pi$ rel. dev. | $E$ | $E/\sqrt{x}$ | slope | $R$ / bound |
|---|---|---|---|---|---|---|---|---|
| 3 | 1.000302 | 0.499108 (0.5) | $-0.18\%$ | $-0.05\%$ | 2085.90 | 2.086 | 0.506 | 13.18 / 27.6 (0.48) |
| 4 | 0.998751 | 0.498333 (0.5) | $-0.33\%$ | $-0.19\%$ | 2083.89 | 2.084 | 0.502 | 13.17 / 27.6 (0.48) |
| 5 | 1.000316 | 0.249576 (0.25) | $-0.17\%$ | $-0.04\%$ | 2013.32 | 2.013 | 0.511 | 12.88 / 55.3 (0.23) |
| 6 | 1.000302 | 0.499108 (0.5) | $-0.18\%$ | $-0.05\%$ | 2085.90 | 2.086 | 0.506 | 25.66 / 55.3 (0.46) |
| 8 | 0.999188 | 0.248783 (0.25) | $-0.49\%$ | $-0.37\%$ | 4054.54 | 4.055 | 0.514 | 13.17 / 55.3 (0.24) |
| 12 | 0.999853 | 0.248951 (0.25) | $-0.42\%$ | $-0.31\%$ | 4047.93 | 4.048 | 0.520 | 25.66 / 110.5 (0.23) |

So $E(x)/\sqrt{x}$ settles near $2.1$ for $\varphi=2$ (and $n=5$) and
near $4.05$ for $n=8,12$: the $\sqrt{x}$-scale pieces are the split
$e\ge2$ powers ($\approx\sqrt{x}$) and the nonsplit $e=1$ primes with
$f=2$ (density $\#\{a\bmod n:\operatorname{ord}_n a=2\}/\varphi(n)$ of
$\sqrt{x}$-sized primes: $1/2$ for $n=3,4,6$, $1/4$ for $n=5$, $3/4$ for
$n=8,12$, times the weight $\varphi$). Dividing by $\log x$ then sends
the normalised error down like $c_n/\log x$ — the observed decrease.

**$E$-parts at $x=10^6$** (split $e\ge2$ / nonsplit $e=1$ / nonsplit
$e\ge2$ / ramified $p\mid n$):

| $n$ | split $e\ge2$ | nonsplit $e{=}1$ | nonsplit $e\ge2$ | ramified |
|---|---|---|---|---|
| 3 | 1040.01 | 988.49 | 44.21 | 13.18 |
| 4 | 1037.26 | 990.87 | 42.59 | 13.17 |
| 5 | 1029.11 | 928.98 | 42.35 | 12.88 |
| 6 | 1040.01 | 987.10 | 33.12 | 25.66 |
| 8 | 957.93 | 2955.21 | 128.23 | 13.17 |
| 12 | 930.66 | 2984.28 | 107.33 | 25.66 |

Excluding the ramified terms entirely ($\psi_K'$, $E'$) changes
$E/( \sqrt{x}\log x)$ at $10^6$ only from $(0.1510,0.1508,0.1457,0.1510,0.2935,0.2930)$
to $(0.1500,0.1499,0.1448,0.1491,0.2925,0.2911)$: the $p\mid n$
contribution is $\le1.3\%$ of $E$ (and $\le25.66$ absolute, versus the
bound $\varphi\log x\cdot\#\{p\mid n\}$ in the table above) — consistent
with the $O(\log x)$ ramified scale, and immaterial to the isolation
trend. For $n=6$ the $p=2$ term ($e=1$, $f=2$) sits in the ramified
column while for $n=3$ the same prime sits in the nonsplit columns;
the totals $\psi_K,E$ agree exactly, as they must.

## 4. Verdict criteria (fixed in the script)

Confirmed iff, for every $n$: factorisation matches the closed formula;
$|\psi_K/x-1|\le0.02$ at $10^6$; $|\theta_{\mathrm{split}}/(x/\varphi)-1|\le0.05$
and $|(\pi_{\mathrm{split}}/\pi)/(1/\varphi)-1|\le0.05$ at $10^6$;
$\max_{x\ge10^4}|E|/(\sqrt{x}\log x)\le1.0$; normalised error smaller at
$10^6$ than at $10^3$; log-log slope of $E$ ($10^4\to10^6$) in
$[0.3,0.7]$; and $\psi_K,E$ identical for $n=3,6$. All criteria pass
(`verdict.criteria` in the JSON; global max normalised error for
$x\ge10^4$ is $0.4125$). Hence:

> **[isolation error $O(\sqrt{x}\log x)$ confirmed numerically]** — no anomalies.

## 5. Caveats

1. **Notation.** As in §1: the density targets in the task are
   $1/\varphi(n)$ under its own "$n=\varphi(n)$" convention.
2. **Finite range.** Evidence is at $x\le10^6$ only. The $O(\sqrt{x}\log x)$
   statement itself rests on the decomposition in §1 (nonsplit primes
   have $p\le\sqrt{x}$; higher powers are smaller still;
   $\theta(y)\ll y$), which this computation illustrates but does not prove.
3. **Duplicate field.** $\mathbb{Q}(\zeta_3)=\mathbb{Q}(\zeta_6)$; the
   $n=3,6$ rows are a bookkeeping cross-check (identical $\psi_K,E$,
   different $p\mid n$ bookkeeping at $p=2$), not independent fields.
4. **Small $x$.** At $x=100$ the normalised errors for $n=5,12$ rise
   into $x=10^3$; the decreasing/bounded claims are stated for
   $x\ge10^3$ (decrease) and $x\ge10^4$ (bound $\le1$), where they hold
   with wide margin. Even at $x=100$ all values are $\le0.59$.
5. **Floating point.** $\psi_K$ components are `math.fsum` sums of
   exactly determined terms $gf\log p$; the asserted identities
   (split-$e1$ $=\varphi\theta_{\mathrm{split}}$, component sums) hold to
   relative $10^{-6}$, far below every reported effect.

## 6. JSON map

`per_n.<n>.checkpoints[]`: `psi_K`, `psi_K_over_x`,
`psi_K_excluding_ramified_p_divides_n_psi_prime`, `theta_split`,
`pi_split`/`pi_all` and relative deviations,
`phi_times_theta_split`, `E_isolation_error_psi_minus_phi_theta_split`,
`E_excluding_ramified`, `E_parts`, `components`, ramified contribution
and bound, `E_over_sqrtx_logx`, `E_over_sqrtx`.
`per_n.<n>.trend_summary`: normalised errors by checkpoint, maxima,
$10^3\to10^6$ decrease, log-log slope. Factorisation records under
`ramified_direct_factorisation_Phi_n_mod_p` and
`unramified_factorisation_spotcheck_p_le_29`; verdict under `verdict`.
