# Phase 44 (S2) — Degree/Density Data: $[K_{m,n}:\mathbb Q]$, Empirical $c_{m,n}$ at $10^7$, and Cyclotomic $\psi_K$ Sanity

**Status.** Research computation only. No Lean files were edited, and
nothing here is a Lean proof of any density statement. This file
*implements and numerically validates* the Phase-43 S1 degree formula
against the Phase-43 S2 empirical level counts, and sanity-checks the
prime-ideal-theorem mechanism ($\psi_K(x)\sim x$) on cyclotomic fields.

**Deliverables.**

- `research/phase44/computational/phase44_degrees.py` (stdlib only)
- `research/phase44/computational/phase44_degrees.json` (full matrices)
- `research/phase44/PHASE44_DEGREE_DATA.md` (this file)

**Reproduction.** From the repo root:
`python research\phase44\computational\phase44_degrees.py`
(last run: 5.528 s on Python 3.15.2; the script rewrites
`phase44_degrees.json` next to itself and prints the headline tables).
Inputs read: `research/phase43/computational/phase43_split.json` (S2
empiricals) and `research/phase43/computational/phase43_s1_split_theory.json`
(S1 degrees, cross-check only).

## 0. Verdict

> **[formula matches empiricals]**
>
> For every $k\in\{36,18,10,6\}$ in the Phase-43 JSON and for the
> supplementary own $k=-30$ count, the predicted $c_{m,n}=1/[K_{m,n}:\mathbb Q]$
> matches the empirical $c_{m,n}(10^7)$ on all pairs with
> $c_{m,n}^{\mathrm{pred}}\ge0.02$ to within $1.76\%$ relative
> (maxima per $k$: $0.72\%,\,1.57\%,\,1.51\%,\,1.49\%,\,1.76\%$), with
> no pair showing the factor-$\approx2$ or $\approx\tfrac12$ ratio that
> a wrong $d_2$ would produce. Cyclotomic $\psi_K(x)/x$ at $x=10^6$ is
> within $0.13\%$ of $1$ for all six $n$.
>
> **Discrepancies / caveats list** (none is a formula failure;
> details in §5): (1) $k=-30$ is *absent* from `phase43_split.json`
> — the Phase-43-JSON comparison is four-$k$ only, closed by a
> supplementary own $10^7$ count at §3; (2) pairs with tiny predicted
> $c$ (expected counts $\lesssim$ a few) have wild ratios by Poisson
> noise and are excluded by the $c^{\mathrm{pred}}\ge0.02$ primary
> cutoff; (3) $\pi_{\mathrm{odd}}$ vs $\pi_{\mathrm{all}}$ denominator
> differs by $1.5\times10^{-6}$ relative; (4) the task's
> "$x^n-1\bmod p$" ramified shorthand is implemented as factorisation
> of $\Phi_n\bmod p$ (the primitive factor of $x^n-1$), §4.2;
> (5) $\mathbb Q(\zeta_3)=\mathbb Q(\zeta_6)$, so $n=3,6$ are one field.

## 1. Degree formula implementation

For squarefree $m,n$, $l=\operatorname{lcm}(m,n)$,
$K_{m,n}=\mathbb Q(\zeta_{2l},4^{1/2m},k^{1/2n})$ (Phase-43 S1,
`PHASE43_SPLIT_THEORY.md` §3):

$$
[K_{m,n}:\mathbb Q]=\varphi(2l)\cdot l_{\mathrm{odd}}\cdot\gcd(m,n)_{\mathrm{odd}}\cdot d_2(m,n,k),
\qquad c_{m,n}=1/[K_{m,n}:\mathbb Q].
$$

Level set (the 18 Phase-43 required levels, `m_required_order` in the
S2 JSON; all squarefree):
$1,2,3,5,6,7,10,11,13,14,15,17,19,21,22,23,26,29$.
Values of $k$: $\{36,18,10,6,-30\}$. That is $18\times18\times5=1620$
predicted degrees. Full $18\times18$ matrices (degree, $d_2$,
$\varphi(2l)$, $l$, $c$) per $k$ are in the JSON under
`predicted.per_k.<k>.*_matrix_rows_m_cols_n_levels_order`
(rows $m$, columns $n$, in the level order above).

### 1.1 The $d_2$ table (Theory Table 3.2)

$d_2$ depends only on $(v_m,v_n)=(v_2(m),v_2(n))$ (each $0$ or $1$ for
squarefree $m,n$), $h_3=\mathbf1[3\mid l_{\mathrm{odd}}]$,
$h_5=\mathbf1[5\mid l_{\mathrm{odd}}]$:

| $(v_m,v_n)$ | $k=36$ | $k=18$ | $k=10$ | $k=6$ | $k=-30$ |
|---|---|---|---|---|---|
| $(0,0)$ | 1 | 2 | 2 | 2 | 2 |
| $(0,1)$ | 2 | 4 | 4 | 4 | 4 |
| $(1,0)$ | 2 | 2 | $4$ if $h_5{=}0$, $2$ if $h_5{=}1$ | $4$ if $h_3{=}0$, $2$ if $h_3{=}1$ | $4$ unless $h_3{=}h_5{=}1$, then $2$ |
| $(1,1)$ | $4$ if $h_3{=}0$, $2$ if $h_3{=}1$ | 4 | $8$ if $h_5{=}0$, $4$ if $h_5{=}1$ | $8$ if $h_3{=}0$, $4$ if $h_3{=}1$ | $8$ unless $h_3{=}h_5{=}1$, then $4$ |

The script implements this table directly (`d2_from_table`) **and**
independently implements the S1 Kummer criterion of Theory §3.4
($s_2=1$: square-in-cyclotomic test via the discriminant criterion;
$s_2=2$: kernel of $(\alpha,\beta)\mapsto 4^{\alpha e_1}k^{\beta e_2}$
in $F^\times/(F^\times)^4$ via the rational fourth-power test,
$e_1=l/m$, $e_2=l/n$). Cross-checks asserted in the script:

- table vs Kummer criterion on **all** squarefree pairs $m,n\le30$
  ($19\times19$ pairs per $k$, 1805 pairs total): **0 mismatches**;
- assembled degrees vs the S1 JSON degree table on the same pairs:
  **0 mismatches**.

(The even-$m,n$ cases are therefore not "incomplete": Table 3.2 plus
the Kummer implementation agree everywhere tested, including the
$(1,0)/(1,1)$ rows where the $h_3/h_5$ drops occur.)

### 1.2 Degree examples ($c_{m,n}=1/\text{degree}$)

| $(m,n)$ | $k=36$ | $k=18$ | $k=10$ | $k=6$ | $k=-30$ |
|---|---|---|---|---|---|
| (1,1) | 1 | 2 | 2 | 2 | 2 |
| (2,1) | 4 | 4 | 8 | 8 | 8 |
| (1,2) | 4 | 8 | 8 | 8 | 8 |
| (2,2) | 8 | 8 | 16 | 16 | 16 |
| (3,3) | 18 | 36 | 36 | 36 | 36 |
| (6,6) | 72 | 144 | 288 | 144 | 288 |
| (10,1) | 80 | 80 | 80 | 160 | 160 |
| (1,10) | 80 | 160 | 160 | 160 | 160 |
| (15,15) | 1800 | 3600 | 3600 | 3600 | 3600 |
| (29,29) | 23548 | 47096 | 47096 | 47096 | 47096 |

E.g. $c_{1,1}=1,\tfrac12,\tfrac12,\tfrac12,\tfrac12$ and
$c_{2,1}=\tfrac14,\tfrac14,\tfrac18,\tfrac18,\tfrac18$ for
$k=36,18,10,6,-30$. (Outside the 18-level grid but inside the
$\le30$ cross-check: $(30,1)$ has degree $480$ for all five $k$,
$c=1/480$ — the $h_3=h_5=1$ drop for $k=-30$ included.)

## 2. Empirical comparison at $X=10^7$ (Phase-43 S2 JSON)

Source counts: `per_k.<k>.checkpoints.10000000.level_count_union_matrix`
restricted to the 18 required levels (script asserts the derived
$\text{count}/\pi_{\mathrm{odd}}$ reproduces the stored
`empirical_c_required_odd_denom_matrix` to $<10^{-12}$).
$\pi_{\mathrm{odd}}=664578$, $\pi_{\mathrm{all}}=664579$; primary
denominator $\pi_{\mathrm{odd}}$. Per pair:
$\text{emp}=\text{count}/\pi_{\mathrm{odd}}$,
$\text{ratio}=\text{emp}/\text{pred}$,
$\text{rel dev}=\text{ratio}-1$.
Full $18\times18$ count/emp/pred/ratio matrices per $k$ are in the
JSON under `empirical_phase43_at_1e7.per_k.<k>.*_matrix*`.

**Primary cutoff** $c^{\mathrm{pred}}\ge0.02$ (Phase-43 S1
convention; expected count $\ge13291$, binomial-scale
$\sigma_{\mathrm{rel}}\lesssim0.87\%$ at the boundary). The
$z$-scale listed is $\text{rel dev}/\sqrt{(1-c)/( \pi_{\mathrm{odd}}c)}$
(a scale gauge only — level sets for different $(m,n)$ are nested/
correlated, not independent trials; the $(36;(1,1))$ pair with
$c^{\mathrm{pred}}=1$ has $\sigma=0$ and is excluded from $z$):

| $k$ | $n$ pairs | max $\lvert$rel dev$\rvert$ | worst $(m,n)$ | mean $\lvert$rel$\rvert$ | RMS rel | ratio range | max $\lvert z\rvert$ |
|---|---|---|---|---|---|---|---|
| 36 | 17 | 0.7159% | (1,5) | 0.3225% | 0.4016% | [0.992841, 1.001120] | 1.34 |
| 18 | 15 | 1.5700% | (3,2) | 0.6520% | 0.8043% | [0.984300, 0.999771] | 1.87 |
| 10 | 13 | 1.5050% | (6,1) | 0.5427% | 0.6818% | [0.984950, 0.999112] | 1.79 |
| 6  | 15 | 1.4906% | (1,6) | 0.6101% | 0.7785% | [0.985094, 0.999874] | 1.77 |
| $-30$* | 13 | 1.7578% | (1,6) | 0.7292% | 0.9259% | [0.982422, 1.000325] | 2.09 |

\* supplementary own count, §3 (not in the Phase-43 JSON).

Worst pairs at the primary cutoff: $k=36$: $(1,5)$ pred $0.05$,
emp $0.0496420$, count $32991$, ratio $0.992841$;
$k=18$: $(3,2)$ pred $0.0208333$, emp $0.0205062$, count $13628$,
ratio $0.984300$; $k=10$: $(6,1)$ pred $0.0208333$, emp $0.0205198$,
count $13637$, ratio $0.984950$; $k=6$: $(1,6)$ pred $0.0208333$,
emp $0.0205228$, count $13639$, ratio $0.985094$;
$k=-30$*: $(1,6)$ pred $0.0208333$, emp $0.0204671$, count $13602$,
ratio $0.982422$.

### 2.1 Sensitivity to the cutoff, and worst-5 lists

| $k$ | cutoff | $n$ | max $\lvert$rel$\rvert$ | worst $(m,n)$ |
|---|---|---|---|---|
| 36 | $\ge0.01$ | 25 | 1.5845% | (3,6) |
| 36 | $\ge0.005$ | 39 | 2.3320% | (1,15) |
| 18 | $\ge0.01$ | 20 | 1.6766% | (1,7) |
| 18 | $\ge0.005$ | 29 | 3.5346% | (3,6)† |
| 10 | $\ge0.01$ | 19 | 1.7723% | (6,2) |
| 10 | $\ge0.005$ | 26 | 2.2345% | (6,3) |
| 6 | $\ge0.01$ | 18 | 1.5845% | (6,3) |
| 6 | $\ge0.005$ | 25 | 3.6646% | (3,6)† |
| $-30$* | $\ge0.01$ | 17 | 2.0900% | (6,2) |
| $-30$* | $\ge0.005$ | 24 | 3.7729% | (3,6) |

† tied with $(6,6)$ (identical count and prediction).

Worst 5 by $\lvert$rel dev$\rvert$ among pairs with
$c^{\mathrm{pred}}\ge0.005$ (pred, emp, count, ratio):

- $k=36$: $(1,15)$ $0.00833333,0.00813900,5409,0.976680$;
  $(10,2)$ $0.00625,0.00612118,4068,0.979388$;
  $(2,7)$ $0.00595238,0.00605497,4024,1.017235$;
  $(3,6)$ and $(6,3)$ $0.0138889,0.0136688,9084,0.984155$.
- $k=18$: $(3,6)$ and $(6,6)$ $0.00694444,0.00669899,4452,0.964654$;
  $(2,7)$ $0.00595238,0.00576907,3834,0.969205$;
  $(1,10)$ and $(2,10)$ $0.00625,0.00607152,4035,0.971444$.
- $k=10$: $(6,3)$ $0.00694444,0.00678927,4512,0.977655$;
  $(3,6)$ $0.00694444,0.00679529,4516,0.978522$;
  $(5,5)$ $0.005,0.00489333,3252,0.978666$;
  $(1,10)$ and $(2,10)$ $0.00625,0.00613923,4080,0.982277$.
- $k=6$: $(3,6)$ and $(6,6)$ $0.00694444,0.00668996,4446,0.963354$;
  $(5,5)$ $0.005,0.00487678,3241,0.975356$;
  $(10,1)$ $0.00625,0.00612118,4068,0.979388$;
  $(6,3)$ $0.0138889,0.0136688,9084,0.984155$.
- $k=-30$* (supplementary): $(3,6)$ $0.00694444,0.00668244,4441,0.962271$;
  $(6,3)$ $0.00694444,0.00668394,4442,0.962487$;
  $(1,10)$ $0.00625,0.00602939,4007,0.964702$;
  $(6,2)$ $0.0104167,0.0101990,6778,0.979100$;
  $(10,1)$ $0.00625,0.00612118,4068,0.979388$.

Even at the looser cutoff every maximum is $\le3.78\%$, and every
worst pair is a $\le2.6\sigma$ fluctuation on the binomial scale —
the signature of finite-$X$ noise at $\pi(10^7)\approx6.6\times10^5$,
not of a wrong degree (a wrong $d_2$ factor would shift a whole
parity/$h_3h_5$ pattern by $\times2$ or $\times\tfrac12$).

### 2.2 Why tiny $c$ is excluded

Over all 324 pairs (no cutoff) the extreme ratios come from pairs
with expected counts of order 1: e.g. for $k=36$ the smallest
prediction on the grid is $(29,26)$ with $c^{\mathrm{pred}}\approx
1.97\times10^{-6}$ (expected count $1.31$), and $(19,26)$ has
count $9$ against expectation $3.1$ (ratio $\approx2.89$); for
$k=-30$* the smallest is $(26,29)$, $c^{\mathrm{pred}}\approx
9.87\times10^{-7}$ (expected count $0.66$). Such pairs carry no
information about the degree at $X=10^7$ and are reported in the
JSON matrices but excluded from every headline statistic above.

## 3. Supplementary $k=-30$ empiricals (own count)

`phase43_split.json` contains **no** $k=-30$ empiricals
(`ks_present=[36,18,10,6]`), so the §2 comparison for $k=-30$ would
be vacuous from that source alone. The script therefore also counts
$\mathrm{levelCountFour}(-30,X,m,n)$ itself at the same $X=10^7$,
same 18 levels, literal definitions ($t=(p-1)/2$; $m\mid t$,
$n\mid t$, $4^{t/m}\equiv(-30)^{t/n}\equiv1\pmod p$), with the
exact filter "$(-30)^t\not\equiv1\Rightarrow$ no $n$ works".
Validation: the fast counter reproduces a brute-force all-pairs
pass at $X=10^3$ with exact integer equality, and its
$\pi_{\mathrm{odd}}=664578$ matches Phase-43. Full matrices are in
the JSON under `supplementary_minus30_own_at_1e7`. Headline results
are the $k=-30$* rows of §2 (max $1.7578\%$ at $c^{\mathrm{pred}}\ge0.02$).
Spot pairs: $(2,1)$ count $82921$, emp $0.124772$, pred $0.125$,
ratio $0.998179$; $(6,1)$ count $13637$, emp $0.020520$, pred
$0.020833$, ratio $0.984950$; $(10,1)$ count $4068$, emp $0.006121$,
pred $0.00625$, ratio $0.979388$; $(15,15)$ count $190$, emp
$0.000285896$, pred $0.000277778$, ratio $1.029225$ (expected count
$\approx185$).

Context (not used as primary evidence): Phase-43 S1's own $k=-30$
count at $X=10^6$ ($\pi_{\mathrm{all}}$ denominator) gave max
$|\mathrm{rel}|=3.386\%$ at $c^{\mathrm{pred}}\ge0.02$ — consistent
with, and superseded at the larger $X$ by, the $1.7578\%$ above.

## 4. Cyclotomic $\psi_K$ sanity ($K=\mathbb Q(\zeta_n)$)

### 4.1 Definition and splitting rule

$\psi_K(x)=\sum_{\mathfrak p}\sum_{e\ge1,\,N{\mathfrak p}^e\le x}\log N{\mathfrak p}$
(prime-ideal powers included). Grouped by the rational prime $p$
below: each of the $g$ primes above $p$ has norm $p^f$, contributing
$g\cdot f\log p$ per power $e$ with $p^{fe}\le x$.
($\theta_K$, the $e=1$ part only, is also stored; both satisfy
$\sim x$, their difference being $O(\sqrt{x}\log x)$.)

- $p\nmid n$: $f=\operatorname{ord}_n(p)$ (multiplicative order of
  $p\bmod n$), $g=\varphi(n)/f$, $e=1$.
- $p\mid n$: write $n=p^a n_0$, $p\nmid n_0$. Then
  $f=\operatorname{ord}_{n_0}(p)$ ($f=1$ if $n_0\le2$),
  $g=\varphi(n_0)/f$, $e=\varphi(n)/(fg)$; always $efg=\varphi(n)$.
  (Note $p\mid n$ does not always ramify: $(n,p)=(6,2)$ has $e=1$.)

### 4.2 Direct factorisation validation (ramified primes)

For every $p\mid n$ the script factors $\Phi_n\bmod p$ over
$\mathbb F_p$ directly (extracting distinct irreducible factors by
trial division with all monic polynomials; $\Phi_n$ is the primitive
factor of $x^n-1$, i.e. the factor whose roots are the primitive
$n$-th roots defining $\mathbb Q(\zeta_n)$ — the remaining factors
of $x^n-1$ belong to proper divisors and give primes of smaller
cyclotomic fields, not of $K$). The distinct factor degrees must be
$[f]$ repeated $g$ times. Coefficients are low-to-high:

| $n$ | $p$ | $n_0$ | $f$ | $g$ | $e$ | $\Phi_n\bmod p$ | distinct factor degs |
|---|---|---|---|---|---|---|---|
| 3 | 3 | 1 | 1 | 1 | 2 | $[1,1,1]$ | $[1]$ ✓ |
| 4 | 2 | 1 | 1 | 1 | 2 | $[1,0,1]$ | $[1]$ ✓ |
| 5 | 5 | 1 | 1 | 1 | 4 | $[1,1,1,1,1]$ | $[1]$ ✓ |
| 6 | 2 | 3 | 2 | 1 | 1 | $[1,1,1]$ | $[2]$ ✓ |
| 6 | 3 | 2 | 1 | 1 | 2 | $[1,2,1]$ | $[1]$ ✓ |
| 8 | 2 | 1 | 1 | 1 | 4 | $[1,0,0,0,1]$ | $[1]$ ✓ |
| 12 | 2 | 3 | 2 | 1 | 2 | $[1,0,1,0,1]$ | $[2]$ ✓ |
| 12 | 3 | 4 | 2 | 1 | 2 | $[1,0,2,0,1]$ | $[2]$ ✓ |

All 8 cases match the $n_0$-rule (asserted in-script; $\Phi_n$ over
$\mathbb Z$ is also stored in the JSON). Ramified contributions are
included in $\psi_K$; excluding all $p\mid n$ instead would change
$\psi_K(10^6)$ by only $12.9$–$25.7$ absolute
($1.3$–$2.6\times10^{-5}$ relative to $x$) — negligible, as expected,
but the included values are the exact ones.

### 4.3 $\psi_K(x)/x$ trend

| $n$ ($\varphi(n)$) | $x=10^3$ | $x=10^4$ | $x=10^5$ | $x=10^6$ | $\psi_K(10^6)$ | $\theta_K(10^6)/10^6$ |
|---|---|---|---|---|---|---|
| 3 (2) | 0.989519 | 1.007837 | 1.001801 | 1.000302 | 1000301.601 | 0.999205 |
| 4 (2) | 0.987968 | 1.004189 | 1.001541 | 0.998751 | 998750.775 | 0.997658 |
| 5 (4) | 0.989467 | 1.008775 | 0.999382 | 1.000316 | 1000315.598 | 0.999233 |
| 6 (2) | 0.989519 | 1.007837 | 1.001801 | 1.000302 | 1000301.601 | 0.999205 |
| 8 (4) | 0.989784 | 0.993893 | 1.005965 | 0.999188 | 999187.719 | 0.998089 |
| 12 (4) | 0.949041 | 1.010519 | 1.001055 | 0.999853 | 999852.553 | 0.998792 |

Reading: at $x=10^6$ every ratio is within $0.13\%$ of $1$ (largest
deviation $n=4$: $0.998751$); at $x=10^3$ all are within $1.21\%$
except $n=12$ at $0.949041$ ($-5.1\%$, a small-$x$ fluctuation).
This is the expected $\psi_K(x)\sim x$ trend and, in particular,
exercises exactly the norm-size mechanism of Phase-43 Theory §6.3
(split primes contribute $\varphi(n)\log p$ per rational prime;
non-split primes contribute only through $p^f\le x$). Finite
checkpoints are sanity evidence, not a proof of the prime ideal
theorem.

Internal checks: $n=1$ ($K=\mathbb Q$) reproduces the classical
$\psi(x)$ exactly at all checkpoints
($\psi(10^6)=999586.597$, ratio $0.999587$; this is the same code
path through the general splitting routine, cross-checked against
an independent prime-power sum); and $n=3$ vs $n=6$ give *identical*
$\psi_K$ at every checkpoint, as they must since
$\mathbb Q(\zeta_3)=\mathbb Q(\zeta_6)$ (their $p\mid n$ bookkeeping
differs — for $n=6$ the prime $2$ sits in the $p\mid n$ bucket with
$e=1$ — yet the totals agree).

## 5. Discrepancies and caveats (complete list)

1. **$k=-30$ absent from the Phase-43 empirical JSON.** Its `per_k`
   covers only $k\in\{36,18,10,6\}$. Hence §2's headline comparison
   is intrinsically four-$k$ from that source; §3 supplies an own
   $10^7$ count (labelled supplementary everywhere) which matches
   the formula to $1.76\%$ at $c^{\mathrm{pred}}\ge0.02$. This is a
   source-coverage gap, not a formula discrepancy.
2. **Tiny-$c$ pairs.** Without a cutoff, ratios for pairs with
   expected counts $O(1)$ deviate by factors $\approx3$ (§2.2).
   Excluded from all headline statistics by $c^{\mathrm{pred}}\ge0.02$
   (primary) with $0.01/0.005$ sensitivities reported; even at
   $\ge0.005$ maxima stay $\le3.78\%$.
3. **Denominator convention.** $\pi_{\mathrm{odd}}=664578$ vs
   $\pi_{\mathrm{all}}=664579$ scales all emp/ratio values by
   $1-1.5\times10^{-6}$ — three orders below every deviation quoted.
   (Phase-43 S1's $k=-30$ $10^6$ reference used $\pi_{\mathrm{all}}$;
   the relative difference there is $\approx1.3\times10^{-5}$.)
4. **"$x^n-1\bmod p$" shorthand.** The correct object for primes of
   $\mathbb Q(\zeta_n)$ above ramified $p$ is the factorisation of
   $\Phi_n\bmod p$ (primitive part of $x^n-1$); factoring all of
   $x^n-1$ would mix in primes of proper subfields. Implemented as
   $\Phi_n$ (§4.2); the $n_0$-splitting rule and the direct
   factorisation agree in all 8 cases.
5. **Duplicate field.** $n=3$ and $n=6$ define the same field; their
   identical $\psi_K$ rows are a cross-check, not independent data.
6. **$\psi_K$ vs $\theta_K$.** Phase-43 Theory §6.3 writes
   $\psi_K(x)=\sum_{N{\mathfrak p}\le x}\log N{\mathfrak p}$ (i.e.
   $\theta_K$ here). The task's definition includes prime-ideal
   powers ($\psi_K$ here). Both are computed; both ratios tend to
   $1$ at the checkpoints ($\theta_K(10^6)/10^6$ within $0.24\%$ of
   $1$), so the distinction is immaterial at these $x$.
7. **$z$-values are indicative only.** Level sets across $(m,n)$ are
   nested/correlated, so binomial $z$'s are a fluctuation scale, not
   independent-trial $p$-values. No conclusion rests on them alone.

No other discrepancies were found: the $d_2$ table, the Kummer
implementation, and the S1 degree table agree on all 1805 tested
pairs; every non-tiny empirical ratio lies in $[0.962,1.018]$
($c^{\mathrm{pred}}\ge0.005$, all five $k$).

## 6. Files, reproducibility, references

- Script: `research/phase44/computational/phase44_degrees.py`
  (stdlib only; sieves to $10^7$ for the supplementary $k=-30$ count
  and to $10^6$ for $\psi_K$; total runtime $\approx$5–6 s, well
  under the 12-minute budget). It asserts, and would fail loudly
  without: squarefreeness of the 18 levels; Table-3.2 vs Kummer
  $d_2$ agreement ($\le30$); degree agreement with the S1 JSON;
  emp-matrix derivation vs the stored Phase-43 matrix ($<10^{-12}$);
  fast vs brute $k=-30$ counts at $10^3$; $\pi_{\mathrm{odd}}$ sieve
  agreement; $n=1$ vs classical $\psi$; $\Phi_n\bmod p$ factorisation
  vs the $n_0$-rule at every $p\mid n$.
- Data: `research/phase44/computational/phase44_degrees.json`
  (predicted degree/$d_2$/$\varphi(2l)$/$l$/$c$ matrices for
  $k\in\{36,18,10,6,-30\}$; Phase-43 count/emp/pred/ratio matrices
  for $k\in\{36,18,10,6\}$; supplementary $k=-30$ matrices;
  $\psi_K/\theta_K$ checkpoint tables, ramified-contribution and
  $\Phi_n\bmod p$ validation records, trend summary, verdict object,
  per-section timings).
- Theory source: `research/phase43/PHASE43_SPLIT_THEORY.md`
  (§3 degrees/Table 3.2, §6.3 prime-ideal-theorem route);
  empiricals: `research/phase43/computational/phase43_split.json`
  (+`PHASE43_SPLIT_DATA.md`); S1 degrees:
  `research/phase43/computational/phase43_s1_split_theory.json`.

**Final verdict: [formula matches empiricals]** — with the
discrepancies/caveats list of §5 (source gap for $k=-30$ in the
Phase-43 JSON, closed supplementarily; tiny-$c$ noise excluded;
no substantive formula discrepancy found), and the cyclotomic
$\psi_K(x)/x\to1$ trend confirmed at $x\le10^6$.
