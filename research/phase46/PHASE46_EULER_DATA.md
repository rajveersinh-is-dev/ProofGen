# Phase 46 (S2) — Euler Product Data for $\zeta_K(s)$, $K=\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-3})$

**Status.** Research computation only. No Lean files were edited, and nothing
here is a Lean proof. This file numerically validates the Euler-product
identity for the Dedekind zeta functions of $\mathbb{Q}(i)$ and
$\mathbb{Q}(\sqrt{-3})$ at $s\in\{1.5,2,3\}$, with all ideal-counting
coefficients obtained by direct lattice enumeration up to $10^5$.

**Deliverables.**

- `research/phase46/computational/phase46_euler.py` (stdlib only)
- `research/phase46/computational/phase46_euler.json` (full per-prime local-factor records, checkpoint tables, checksums)
- `research/phase46/PHASE46_EULER_DATA.md` (this file)

**Reproduction.** From the repo root:

`python research\phase46\computational\phase46_euler.py`

(last recorded run: exit 0, 1.74 s script-reported, Python 3.15.2; the script
rewrites `phase46_euler.json` next to itself and prints the verdict + tables).

## 0. Verdict

> **[local factor identity verified]**

Evidence, per field ($K=\mathbb{Q}(i)$ resp. $\mathbb{Q}(\sqrt{-3})$):

- Enumerated $a(n)=\#\{\text{ideals of norm }n\}$ for all $n\le 10^5$ by
  counting lattice elements of norm $n$ and dividing by the number of units
  (4 resp. 6): **0 divisibility violations** in either field.
- Enumerated $a(n)$ agrees with the prime-factorisation/splitting formula
  for **all** $n\le 10^5$: **0 mismatches** in either field.
- Multiplicativity $a(mn)=a(m)a(n)$ for coprime $m,n$, tested on the
  *enumerated* $a$: 24,463 exhaustive pairs ($m,n\le 200$) + 20,000 seeded
  random pairs ($m,n\le 316$), **0 failures** in either field.
- Local factors at every rational prime $p\le 199$ (46 primes × 3 values of
  $s$ = 138 records per field): enumerated $a(p^e)$ matches the splitting
  prediction ($e+1$ / $1_{2\mid e}$ / $1$) at all 181 prime powers
  $p^e\le 10^5$ per field; the enumerated partial sum $\sum_{p^e\le10^5}$
  differs from the closed form $\prod_{\mathfrak p\mid p}(1-N\mathfrak p^{-s})^{-1}$
  only by the positive tail $\sum_{p^e>10^5}$ (max $7.0\times10^{-8}$ resp.
  $1.9\times10^{-7}$), and the series extended with the verified prime-power
  formula agrees with the closed form to $\le 2.3\times10^{-16}$.
- Partial products at $X=10^5$: $D_X=\sum_{n\le X}a(n)n^{-s}
  \le P_X=\prod_{N\mathfrak p\le X}(1-N\mathfrak p^{-s})^{-1}\le\zeta_K(s)$
  for all six (field, $s$) pairs, with $P_X-D_X$ and both gaps to
  $\zeta_K(s)$ shrinking at every checkpoint $X=10,10^2,10^3,10^4,10^5$
  (§5). At $X=10^5$, $P_X-D_X$ is $3.9\times10^{-3}$ ($s=1.5$),
  $6.6\times10^{-6}$ ($s=2$), $3.4\times10^{-11}$ ($s=3$) for
  $\mathbb{Q}(i)$, and $2.9\times10^{-3}$, $5.0\times10^{-6}$,
  $2.6\times10^{-11}$ for $\mathbb{Q}(\sqrt{-3})$.

**Discrepancies: none.** Caveats are collected in §7 (this is finite-range
numerical evidence, not a proof; the reference values $\zeta_K(s)$ use the
standard factorisation $\zeta_K=\zeta(s)L(s,\chi_D)$ and are used only to
measure the gaps $\zeta_K-P_X$, $\zeta_K-D_X$).

## 1. Method

For $\Re s>1$, $\zeta_K(s)=\sum_{\mathfrak a}N\mathfrak a^{-s}
=\sum_{n\ge1}a(n)n^{-s}=\prod_{\mathfrak p}(1-N\mathfrak p^{-s})^{-1}$,
$a(n)=\#\{\text{ideals of norm }n\}$. The local factor at a rational prime
$p$ is $\sum_{e\ge0}a(p^e)p^{-es}=\prod_{\mathfrak p\mid p}(1-N\mathfrak p^{-s})^{-1}$.

**Splitting used** (and independently confirmed by the enumeration, §4):

| field | ramified | split: $p\equiv1$ | inert |
|---|---|---|---|
| $\mathbb{Q}(i)$ | $p=2$: one $\mathfrak p$, $N\mathfrak p=2$ | $p\equiv1\ (4)$: two $\mathfrak p$, $N\mathfrak p=p$ each | $p\equiv3\ (4)$: one $\mathfrak p=(p)$, $N\mathfrak p=p^2$ |
| $\mathbb{Q}(\sqrt{-3})$ | $p=3$: one $\mathfrak p$, $N\mathfrak p=3$ | $p\equiv1\ (3)$: two $\mathfrak p$, $N\mathfrak p=p$ each | $p\equiv2\ (3)$: one $\mathfrak p=(p)$, $N\mathfrak p=p^2$ |

Hence $a(p^e)=e+1$ (split), $a(p^e)=\mathbf 1_{2\mid e}$ (inert),
$a(p^e)=1$ (ramified), and for general $n$,
$a(n)=\prod_{p\ \mathrm{split}}(e_p+1)$ if every inert exponent is even,
else $a(n)=0$ (ramified primes contribute a factor $1$).

**Enumeration.** Both rings are PIDs (class number 1), so nonzero ideals are
in bijection with elements modulo units. Multiplication by units partitions
$\{x\ne0:Nx=n\}$ ($n\ge1$) into free orbits of size $|\mathcal O_K^\times|$,
so $a(n)=\#\{x:Nx=n\}/|\mathcal O_K^\times|$.

- $\mathbb{Q}(i)$: $N(a+bi)=a^2+b^2$, 4 units, $|a|,|b|\le\sqrt{10^5}=316$;
  $633^2=400{,}689$ lattice points tested.
- $\mathbb{Q}(\sqrt{-3})$: Eisenstein integers $\mathbb{Z}[\omega]$,
  $\omega=e^{2\pi i/3}$, $N(x+y\omega)=x^2-xy+y^2$, 6 units. Since
  $x^2-xy+y^2=(x-y/2)^2+\tfrac34y^2\ge\tfrac34y^2$ (and symmetrically in
  $x$), $|x|,|y|\le\sqrt{4\cdot10^5/3}=365.1$; $731^2=534{,}361$ points tested.

**Reference values.** $\zeta_K(s)=\zeta(s)L(s,\chi_D)$ with $\chi_4$
(period 4: $+1$ at $n\equiv1$, $-1$ at $n\equiv3\pmod4$) resp. $\chi_{-3}$
(period 3: $+1$ at $n\equiv1$, $-1$ at $n\equiv2\pmod3$). $\zeta(s)$ is
computed from the alternating eta series $\zeta(s)=\eta(s)/(1-2^{1-s})$
($N_\eta=2\cdot10^6, 3\cdot10^5, 5\cdot10^4$ for $s=1.5,2,3$; alternating tail
$\le$ first omitted term); $L(s,\chi)$ from its periodic series truncated at
$N=2\cdot10^5$ with Abel-summation tail bound $2MN^{-s}$, $M=\max_t|\sum_{n\le t}\chi(n)|=1$
for both characters. Combined error bounds are in §5.2 and the JSON.

## 2. Enumeration results ($n\le10^5$)

| quantity | $\mathbb{Q}(i)$ | $\mathbb{Q}(\sqrt{-3})$ |
|---|---|---|
| norm form | $a^2+b^2$ | $x^2-xy+y^2$ |
| units | 4 | 6 |
| lattice points tested | 400,689 | 534,361 |
| elements with $1\le N\le10^5$ | 314,196 | 362,796 |
| counts not divisible by unit count | **0** | **0** |
| $A(10^5)=\sum_{n\le10^5}a(n)$ | 78,549 | 60,466 |
| $A(10^5)/10^5$ | 0.785490 | 0.604660 |
| residue $C=\operatorname{res}_{s=1}\zeta_K$ | $\pi/4=0.785398$ | $\pi/(3\sqrt3)=0.604600$ |
| $A(10^5)-C\cdot10^5$ | $+9.2$ | $+6.1$ |
| $\sum a(n)^2$ | 338,431 | 230,242 |
| $\max a(n)$ | 18 | 16 |
| $\#\{n\le10^5:a(n)=0\}$ | 75,972 | 79,909 |
| SHA-256 of $a(1),\dots,a(10^5)$ | `e2edde13…b7a41e` | `74dadaf4…828e8198da9dc77f9` |

(Full checksums in the JSON.) The residues are
$2\pi/(w\sqrt{|\mathrm{disc}|})$: $\mathbb{Q}(i)$: $2\pi/(4\cdot2)$;
$\mathbb{Q}(\sqrt{-3})$: $2\pi/(6\sqrt3)$. The observed
$A(X)/X\to C$ with error $O(10)$ at $X=10^5$ is the expected circle/Eisenstein
lattice-point error scale.

First values $a(1),\dots,a(20)$:

- $\mathbb{Q}(i)$: 1, 1, 0, 1, 2, 0, 0, 1, 1, 2, 0, 0, 2, 0, 0, 1, 2, 1, 0, 2
- $\mathbb{Q}(\sqrt{-3})$: 1, 0, 1, 1, 0, 0, 2, 0, 1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 2, 0

Spot values: $a_{\mathbb{Q}(i)}(25)=3$, $a(34)=2$, $a(49)=1$, $a(50)=3$;
$a_{\mathbb{Q}(\sqrt{-3})}(25)=1$, $a(31)=2$, $a(34)=a(35)=0$, $a(49)=3$,
$a(50)=0$ — all as the splitting law predicts.

## 3. Formula and multiplicativity checks

| check (enumerated $a$) | $\mathbb{Q}(i)$ | $\mathbb{Q}(\sqrt{-3})$ |
|---|---|---|
| formula vs enumeration, all $n\le10^5$ | 0 mismatches | 0 mismatches |
| $a(n)\le d(n)$ violations ($d$ = divisor count) | 0 | 0 |
| exhaustive coprime pairs $m,n\le200$, $mn\le10^5$ | 24,463 tested, 0 failures | 24,463 tested, 0 failures |
| seeded random coprime pairs $m,n\le316$ (seed 20261209) | 20,000 tested, 0 failures | 20,000 tested, 0 failures |

The bound $a(n)\le d(n)$ holds for all $n$ from the formula ($a_K(n)$ is a
product of $(e_p+1)$ over split primes only, or 0) and is used for the
rigorous Dirichlet tail bound in §5.3.

## 4. Local factors at rational primes

For each category the closed form and the predicted prime-power series are
related by $\sum_{e\ge0}(e+1)x^e=(1-x)^{-2}$ (split),
$\sum_k x^{2k}=(1-x^2)^{-1}$ (inert), $\sum_e x^e=(1-x)^{-1}$ (ramified)
with $x=p^{-s}$ — so the numerical content is that the *enumerated*
$a(p^e)$ are exactly the coefficients $e+1$ / $\mathbf 1_{2\mid e}$ / $1$.
Representative records at $s=1.5$ (full records for all $p\le199$ in JSON):

$\mathbb{Q}(i)$:

| $p$ | type | $N\mathfrak p$ above $p$ | enumerated $a(p^e)$, $e=0,1,\dots$ | closed form | enumerated $\sum_{p^e\le10^5}$ | diff. |
|---|---|---|---|---|---|---|
| 2 | ramified | 2 | 1,1,1,… (to $e=16$) | 1.546918160678 | 1.546918128079 | $3.3\times10^{-8}$ |
| 3 | inert | 9 | 1,0,1,0,… (to $e=10$) | 1.038461538462 | 1.038461535781 | $2.7\times10^{-9}$ |
| 5 | split | 5, 5 | 1,2,3,4,5,6,7,8 | 1.206105942500 | 1.206105901573 | $4.1\times10^{-8}$ |
| 7 | inert | 49 | 1,0,1,0,1,0 | 1.002923976608 | 1.002923951755 | $2.5\times10^{-8}$ |

$\mathbb{Q}(\sqrt{-3})$:

| $p$ | type | $N\mathfrak p$ above $p$ | enumerated $a(p^e)$, $e=0,1,\dots$ | closed form | enumerated $\sum_{p^e\le10^5}$ | diff. |
|---|---|---|---|---|---|---|
| 2 | inert | 4 | 1,0,1,0,… (to $e=16$) | 1.142857142857 | 1.142857134342 | $8.5\times10^{-9}$ |
| 3 | ramified | 3 | 1,1,1,… (to $e=10$) | 1.238313554719 | 1.238313538111 | $1.7\times10^{-8}$ |
| 5 | inert | 25 | 1,0,1,0,1,0,1,0 | 1.008064516129 | 1.008064512000 | $4.1\times10^{-9}$ |
| 7 | split | 7, 7 | 1,2,3,4,5,6 | 1.117411321396 | 1.117411136533 | $1.8\times10^{-7}$ |

Summary over all $p\le199$, $s\in\{1.5,2,3\}$ (138 records per field;
181 enumerated prime powers $p^e\le10^5$ checked per field, 0 mismatches):

| | $\mathbb{Q}(i)$ | $\mathbb{Q}(\sqrt{-3})$ |
|---|---|---|
| max \|extended series − closed form\| | $2.2\times10^{-16}$ | $2.2\times10^{-16}$ |
| max \|enumerated partial − closed form\| | $7.0\times10^{-8}$ at $(p,s)=(53,1.5)$ | $1.8\times10^{-7}$ at $(p,s)=(7,1.5)$ |

The enumerated-partial differences are exactly the positive tails
$\sum_{p^e>10^5}a(p^e)p^{-es}$ (e.g. $\mathbb{Q}(i)$, $p=53$: $53^3>10^5$, tail
starts at $a(53^3)53^{-4.5}=3\cdot53^{-4.5}\approx5\times10^{-8}$); the
extended series (prime-power formula continued until terms $<10^{-19}$)
matches the closed form to machine precision in all 276 records.

## 5. Partial Euler products vs Dirichlet sums at $X=10^5$

$P_X=\prod_{N\mathfrak p\le X}(1-N\mathfrak p^{-s})^{-1}$ (9,601 prime-ideal
factors for $\mathbb{Q}(i)$, 9,603 for $\mathbb{Q}(\sqrt{-3})$, split primes
counted twice, inert $\mathfrak p$ counted when $p^2\le X$);
$D_X=\sum_{n\le X}a(n)n^{-s}$ with enumerated $a$. Every $n\le X$ has all
prime-ideal factors of norm $\le X$, while $P_X$ also includes
$n>X$ composed of small prime ideals; hence $D_X\le P_X\le\zeta_K(s)$ and
$P_X-D_X=\sum_{n>X,\,n\ X\text{-smooth}}a(n)n^{-s}\ge0$.

### 5.1 Main table ($X=10^5$)

$\mathbb{Q}(i)$ — $\zeta_K(1.5)=2.2584054056$, $\zeta_K(2)=1.5067030099$,
$\zeta_K(3)=1.1647284039$:

| $s$ | $D_{10^5}$ | $P_{10^5}$ | $P-D$ | $\zeta_K-P$ | $\zeta_K-D$ |
|---|---|---|---|---|---|
| 1.5 | 2.2534384246 | 2.2573317506 | $3.893\times10^{-3}$ | $1.074\times10^{-3}$ | $4.967\times10^{-3}$ |
| 2.0 | 1.5066951569 | 1.5067018030 | $6.646\times10^{-6}$ | $1.207\times10^{-6}$ | $7.853\times10^{-6}$ |
| 3.0 | 1.1647284039 | 1.1647284039 | $3.443\times10^{-11}$ | $4.823\times10^{-12}$ | $3.926\times10^{-11}$ |

$\mathbb{Q}(\sqrt{-3})$ — $\zeta_K(1.5)=1.8390292790$,
$\zeta_K(2)=1.2851909555$, $\zeta_K(3)=1.0626469255$:

| $s$ | $D_{10^5}$ | $P_{10^5}$ | $P-D$ | $\zeta_K-P$ | $\zeta_K-D$ |
|---|---|---|---|---|---|
| 1.5 | 1.8352056598 | 1.8381548989 | $2.949\times10^{-3}$ | $8.744\times10^{-4}$ | $3.824\times10^{-3}$ |
| 2.0 | 1.2851849101 | 1.2851899257 | $5.016\times10^{-6}$ | $1.030\times10^{-6}$ | $6.045\times10^{-6}$ |
| 3.0 | 1.0626469255 | 1.0626469255 | $2.581\times10^{-11}$ | $4.405\times10^{-12}$ | $3.022\times10^{-11}$ |

(At $s=3$ the gaps are below the 10-decimal display precision of $D,P$;
the gap columns are computed before rounding. Full precision in JSON.)

### 5.2 Reference values and their error bounds

$\zeta_K(s)=\zeta(s)L(s,\chi_D)$, tail bounds as in §1:

| field | $s$ | $\zeta(s)$ | $L(s,\chi_D)$ | $\zeta_K(s)$ | error bound |
|---|---|---|---|---|---|
| $\mathbb{Q}(i)$ | 1.5 | 2.6123753481 | 0.8645026479 | 2.2584054056 | $6.0\times10^{-8}$ |
| $\mathbb{Q}(i)$ | 2.0 | 1.6449340668 | 0.9159655942 | 1.5067030099 | $1.1\times10^{-10}$ |
| $\mathbb{Q}(i)$ | 3.0 | 1.2020569032 | 0.9689461463 | 1.1647284039 | $1.1\times10^{-14}$ |
| $\mathbb{Q}(\sqrt{-3})$ | 1.5 | 2.6123753481 | 0.7039682411 | 1.8390292790 | $6.0\times10^{-8}$ |
| $\mathbb{Q}(\sqrt{-3})$ | 2.0 | 1.6449340668 | 0.7813024129 | 1.2851909555 | $1.0\times10^{-10}$ |
| $\mathbb{Q}(\sqrt{-3})$ | 3.0 | 1.2020569032 | 0.8840238118 | 1.0626469255 | $1.0\times10^{-14}$ |

Sanity: $L(2,\chi_4)=0.9159655942$ is Catalan's constant $G$, so
$\zeta_{\mathbb{Q}(i)}(2)=\pi^2G/6=1.5067030099$ ✓; $\zeta(2)=\pi^2/6$ ✓.
As a further independent approach check, the Euler product extended to
$N\mathfrak p\le10^6$ leaves $\zeta_K-P_{10^6}=$
$2.90\times10^{-4}$ ($s=1.5$), $1.02\times10^{-7}$ ($s=2$),
$3.6\times10^{-14}$ ($s=3$) for $\mathbb{Q}(i)$, and
$2.36\times10^{-4}$, $8.7\times10^{-8}$, $3.2\times10^{-14}$ for
$\mathbb{Q}(\sqrt{-3})$ — consistent with the $X=10^5$ Euler gaps shrinking
under the expected $\sim X^{1-s}/\log X$ law (the $s=3$ figures are at the
reference-error level and are not over-interpreted).

### 5.3 Tail bounds for the Dirichlet sums

Since $a_K(n)\le d(n)$ for all $n$ and
$\sum_{n\le t}d(n)\le t(1+\ln t)$, partial summation gives, for $s>1$,
$\sum_{n>X}a(n)n^{-s}\le sX^{1-s}\big[(1+\ln X)/(s-1)+1/(s-1)^2\big]$
(both fields). At $X=10^5$:

| $s$ | rigorous bound | actual tail $\zeta_K-D_{10^5}$, $\mathbb{Q}(i)$ | actual tail, $\mathbb{Q}(\sqrt{-3})$ | leading estimate $CX^{1-s}/(s-1)$, $\mathbb{Q}(i)$ / $\mathbb{Q}(\sqrt{-3})$ |
|---|---|---|---|---|
| 1.5 | 0.13768 | $4.967\times10^{-3}$ | $3.824\times10^{-3}$ | $4.967\times10^{-3}$ / $3.824\times10^{-3}$ |
| 2.0 | $2.703\times10^{-4}$ | $7.853\times10^{-6}$ | $6.045\times10^{-6}$ | $7.854\times10^{-6}$ / $6.046\times10^{-6}$ |
| 3.0 | $1.952\times10^{-9}$ | $3.926\times10^{-11}$ | $3.022\times10^{-11}$ | $3.927\times10^{-11}$ / $3.023\times10^{-11}$ |

The rigorous bound is loose by a factor $\approx$28–50 (it uses
$d(n)$ in place of $a(n)$); the leading estimate from
$A(t)\sim Ct$ tracks the actual tails to a relative $4\times10^{-4}$ or
better at $X=10^5$ (ratios actual/estimate: 0.99994, 0.99988, 0.99963 for
$\mathbb{Q}(i)$; 0.99995, 0.99989, 0.99964 for $\mathbb{Q}(\sqrt{-3})$),
reflecting the small observed errors $A(10^5)-C\cdot10^5$ (+9.2, +6.1).
Since $P_X\le\zeta_K(s)$, the same bound also majorises the Euler gap
$\zeta_K-P_X$; numerically at $s=1.5$, $X=10^5$, $\zeta_K-P_X$ is about
4.4–4.6 times smaller than $\zeta_K-D_X$ in both fields.

### 5.4 Checkpoint convergence ($s=1.5$, the slowest case)

| $X$ | $\zeta_K-D_X$, $\mathbb{Q}(i)$ | $\zeta_K-P_X$, $\mathbb{Q}(i)$ | $P_X-D_X$, $\mathbb{Q}(i)$ | $\zeta_K-D_X$, $\mathbb{Q}(\sqrt{-3})$ | $\zeta_K-P_X$, $\mathbb{Q}(\sqrt{-3})$ | $P_X-D_X$, $\mathbb{Q}(\sqrt{-3})$ |
|---|---|---|---|---|---|---|
| 10 | $4.565\times10^{-1}$ | $3.209\times10^{-1}$ | $1.356\times10^{-1}$ | $3.766\times10^{-1}$ | $2.577\times10^{-1}$ | $1.189\times10^{-1}$ |
| 100 | $1.564\times10^{-1}$ | $7.113\times10^{-2}$ | $8.532\times10^{-2}$ | $1.202\times10^{-1}$ | $5.764\times10^{-2}$ | $6.255\times10^{-2}$ |
| 1,000 | $4.961\times10^{-2}$ | $1.656\times10^{-2}$ | $3.305\times10^{-2}$ | $3.816\times10^{-2}$ | $1.346\times10^{-2}$ | $2.470\times10^{-2}$ |
| 10,000 | $1.571\times10^{-2}$ | $4.102\times10^{-3}$ | $1.161\times10^{-2}$ | $1.209\times10^{-2}$ | $3.335\times10^{-3}$ | $8.754\times10^{-3}$ |
| 100,000 | $4.967\times10^{-3}$ | $1.074\times10^{-3}$ | $3.893\times10^{-3}$ | $3.824\times10^{-3}$ | $8.744\times10^{-4}$ | $2.949\times10^{-3}$ |

All three gaps decrease strictly at every checkpoint. For $s=2$,
$\zeta_K-D_X$ runs $6.62\times10^{-2}, 7.79\times10^{-3}, 7.84\times10^{-4},
7.85\times10^{-5}, 7.85\times10^{-6}$ ($\mathbb{Q}(i)$) and
$5.84\times10^{-2}, 5.97\times10^{-3}, 6.02\times10^{-4}, 6.04\times10^{-5},
6.05\times10^{-6}$ ($\mathbb{Q}(\sqrt{-3})$); for $s=3$,
$2.78\times10^{-3}, 3.87\times10^{-5}, 3.91\times10^{-7}, 3.93\times10^{-9},
3.93\times10^{-11}$ resp.
$2.78\times10^{-3}, 2.95\times10^{-5}, 3.00\times10^{-7}, 3.02\times10^{-9},
3.02\times10^{-11}$ — i.e. $\zeta_K-D_X\sim CX^{1-s}/(s-1)$ (factor $\approx$10
per decade at $s=2$, $\approx$100 at $s=3$), as expected. Full per-checkpoint
$D_X,P_X$ values for all $s$ are in the JSON.

## 6. Verification evidence

- Command: `python research\phase46\computational\phase46_euler.py`
- Exit code: `0`; verdict printed: `local factor identity verified`
  (the script sets this only if every condition in §0 holds; the condition
  booleans are recorded in the JSON under `conditions`).
- Runtime: 1.74 s (script-reported `runtime_seconds` in JSON), Python 3.15.2,
  standard library only.
- Euler products computed both as $\exp(\sum-\log(1-N\mathfrak p^{-s}))$
  (with `math.fsum`) and by direct multiplication: maximum relative
  discrepancy over all checkpoints $\le5.4\times10^{-13}$.
- No Lean files touched; `git status` shows only the three new deliverable
  files under `research/phase46/`.

## 7. Limitations

1. **Finite range.** Enumeration covers $n\le10^5$ and local factors
   $p\le199$; beyond that, agreement relies on the standard splitting law
   and class-number-1 facts quoted in §1. This is numerical evidence for
   the Euler identity in these two cases, not a proof of it (the identity
   itself is a theorem for $\Re s>1$; what is verified here is that the
   *enumerated* ideal counts produce exactly the prime-ideal local factors).
2. **Extended local series.** Summing $a(p^e)$ beyond $p^e\le10^5$ uses the
   prime-power formula; its agreement with the closed form is then the
   algebraic identity $\sum(e+1)x^e=(1-x)^{-2}$ etc. The independent
   numerical content is the match of that formula to the *enumerated*
   $a(p^e)$ (181 prime powers per field) and to all enumerated $a(n)$.
3. **Reference values** $\zeta_K(s)$ assume the standard factorisation
   $\zeta_K=\zeta(s)L(s,\chi_D)$; they are used only to report the gaps in
   §5 (with the explicit error bounds of §5.2), never to establish the
   local-factor identity. The $P_{10^6}$ column (§5.2) corroborates the
   reference independently of the $\zeta L$ factorisation.
4. **Tail bound** in §5.3 uses $a(n)\le d(n)$ for all $n$ (from the splitting
   formula), not enumeration beyond $10^5$; it is rigorous but loose.
   The leading-estimate column is a diagnostic based on $A(t)\sim Ct$.
5. Floating point throughout (`math.fsum` for all long sums); $s=3$ gaps at
   $X=10^5$ ($\sim10^{-11}$) are well above the $\sim10^{-14}$ reference
   error bounds but the $P_{10^6}$ $s=3$ gaps are at that level (§5.2).

## 8. Outcome

**[local factor identity verified]** — for $K=\mathbb{Q}(i)$ and
$K=\mathbb{Q}(\sqrt{-3})$, $s\in\{1.5,2,3\}$: the enumerated ideal counts
$a(n)$, $n\le10^5$, reproduce the Euler local factors
$\prod_{\mathfrak p\mid p}(1-N\mathfrak p^{-s})^{-1}$ at every rational
prime $p\le199$, are multiplicative on coprime arguments (44,463 tested
pairs per field, 0 failures), and the partial Euler products
$\prod_{N\mathfrak p\le10^5}(1-N\mathfrak p^{-s})^{-1}$ and partial Dirichlet
sums $\sum_{n\le10^5}a(n)n^{-s}$ bracket $\zeta_K(s)$ with gaps
$P_{10^5}-D_{10^5}$ of $3.9\times10^{-3}$ / $2.9\times10^{-3}$ at $s=1.5$
shrinking to $\sim10^{-11}$ at $s=3$ (details in §5, full data in
`phase46_euler.json`). No discrepancies of any kind were found.
