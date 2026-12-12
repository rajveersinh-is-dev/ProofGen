# Phase 187 - corrected bounded pair census

**Honest labelling:** everything here is **EVIDENCE**, bounded by `QMAX`.
It is **not proof** of `SignedEquidHypFour`, `HTADFour`, `(A k).Infinite`,
or any Erdős 479 statement.  A found pair is a finite witness; an absent
pair only means absent in the stated box.

## 1. Question and what changed

The Phase 125/130 census excluded any prime `p` for which `4^p-k` was not
completely factored from both numerator and denominator.  That was
structurally blind to hits: a hit only needs **one** prime divisor `q` in a
specified class, and such a `q` can be large (e.g. `k=6, p=211, q=15667`
is a hit, yet `p=211` was excluded as unfactored).

This census does **no complete factorization at all**.  For every prime
`q <= QMAX` it solves

```text
base^p == k (mod q),     base = 4 for n = 2pq,   base = 2 for n = pq,
```

by baby-step giant-step.  The solutions are `p == p0 (mod ord_q(base))`;
every prime `p < q` in that class automatically satisfies
`q | base^p-k`.  The reciprocal condition `p | base^q-k` is then checked
by direct modular exponentiation.  This enumerates all pair hits with
`p < q <= QMAX` without factoring any `4^p-k`.

For `n=2pq` the exact membership criterion also has a 2-adic condition
(`k` must be even); the script always checks final membership directly,
`pow(2,n,n) == k % n`, so a pair congruence is never silently promoted to
a member of `A(k)`.

## 2. Method and bounds

- `QMAX = 100000` (all odd primes `q <= 100000`).
- `X` checkpoints: `1000, 3000, 10000, 30000, 100000`.
- `k in {2, 3, 6, 10, 12, -2, -6, -10}`.
- Variants: `even_2pq` (`base=4`, `n=2pq`) and `odd_pq` (`base=2`, `n=pq`).
- Exact arithmetic throughout: Python integers, `pow(a,e,m)`, no floating
  point in any divisibility test.  The BSGS uses dictionaries and modular
  inverses modulo the prime `q`.
- `H_A(X)`: number of pairs with `p <= X`, `p<q<=QMAX`, both congruence
  conditions, and direct `n | 2^n-k` membership.
- `H_pair(X)`: same but only the two congruence conditions (used to expose
  the 2-adic distinction at odd `k`).
- `E_ord(X) = sum_{p<=X, p not| k, k in <base> mod p} omega_p / ord_p(base)`,
  where `omega_p = #{prime q: p<q<=QMAX, q | base^p-k}`.
- `E_phi(X) = sum_{admissible p<=X} omega_p / phi(ord_p(4))`, the
  `mainTermFour` denominator used by `SignedEquidHypFour`.  Here
  `admissible` means `p>2`, `p not| k`, `k in <4>`, and
  `gcd(dlog_4(k), ord_p(4)) = 1`.

`E_ord` and `E_phi` are **truncated heuristic proxies**: `omega_p` only sees
`q <= QMAX`, so the true full expectation is at least this large.  The ratio
`H/E` is therefore not a rigorous bound in either direction.

The q-major enumeration also computes `a_p = dlog_base(k) mod p` for every
`p <= QMAX` where it exists.  For every reciprocal hit the script checks
`q mod ord_p(base) == a_p`; there were **0 mismatches** in all 16 variant
runs.

## 3. Validation against known witnesses

All checks below are direct modular computations:

```text
k=6  2pq (211,15667) n=6611474: q|4^p-k=True p|4^q-k=True class=True A=True
k=10 2pq (13,641)   n=16666:   q|4^p-k=True p|4^q-k=True class=True A=True
k=12 2pq (239,263)  n=125714:  q|4^p-k=True p|4^q-k=True class=True A=True
k=2  pq  (11,31)    n=341:     q|2^p-k=True p|2^q-k=True class=True A=True
```

Parity distinction (direct exponentiation):

```text
341 = 11*31 in A(2): True
682 = 2*11*31 in A(2): False
pair check 341: 2^31 mod 11 = 2, 2^11 mod 31 = 2
pair check 682: 4^31 mod 11 = 4 (not 2), 4^11 mod 31 = 4 (not 2)
```

So `341` is an odd `pq` member and `682 = 2*341` is not a `2pq` member.

### k=3 record

`4700063497 in A(3)` was verified directly: `True`.  Its factorization is
`19 * 47 * 5263229`, so it is **not** of pair form `2pq` or `pq`.

The supplied statement "censuses below 2e10 see no k=3 solution" is
**REFUTED for unrestricted `A(3)`**: this verified solution is `4.7e9 <
2e10`.  It is only consistent with a census restricted to a shape that
excludes `19*47*5263229` (for example pair form).  This script makes no
unrestricted census claim; its `k=3` pair search is bounded by `QMAX`.

## 4. Primary results: even `n=2pq` (`base=4`)

`H_A`, `E_ord`, `E_phi` are cumulative at each `X`; `QMAX=100000`.

| k | X | H_A | E_ord | H/E_ord | E_phi | H/E_phi | >= half E_ord? | >= half E_phi? |
|--:|--:|--:|--:|--:|--:|--:|:--:|:--:|
| 2 | 1000 | 2 | 2.015 | 0.993 | 2.689 | 0.744 | true | true |
| 2 | 3000 | 2 | 2.420 | 0.826 | 3.162 | 0.633 | true | true |
| 2 | 10000 | 2 | 2.737 | 0.731 | 3.534 | 0.566 | true | true |
| 2 | 30000 | 2 | 2.982 | 0.671 | 3.800 | 0.526 | true | true |
| 2 | 100000 | 2 | 3.107 | 0.644 | 3.953 | 0.506 | true | true |
| 3 | 1000 | 0 | 1.087 | 0.000 | 0.763 | 0.000 | false | false |
| 3 | 3000 | 0 | 1.129 | 0.000 | 0.801 | 0.000 | false | false |
| 3 | 10000 | 0 | 1.170 | 0.000 | 0.850 | 0.000 | false | false |
| 3 | 30000 | 0 | 1.191 | 0.000 | 0.868 | 0.000 | false | false |
| 3 | 100000 | 0 | 1.196 | 0.000 | 0.873 | 0.000 | false | false |
| 6 | 1000 | 1 | 1.384 | 0.722 | 0.927 | 1.078 | true | true |
| 6 | 3000 | 1 | 1.442 | 0.693 | 0.983 | 1.017 | true | true |
| 6 | 10000 | 1 | 1.474 | 0.679 | 1.022 | 0.978 | true | true |
| 6 | 30000 | 1 | 1.494 | 0.669 | 1.042 | 0.960 | true | true |
| 6 | 100000 | 1 | 1.498 | 0.668 | 1.046 | 0.956 | true | true |
| 10 | 1000 | 1 | 0.729 | 1.372 | 1.351 | 0.740 | true | true |
| 10 | 3000 | 1 | 0.766 | 1.305 | 1.390 | 0.719 | true | true |
| 10 | 10000 | 1 | 0.808 | 1.237 | 1.434 | 0.697 | true | true |
| 10 | 30000 | 1 | 0.825 | 1.211 | 1.453 | 0.688 | true | true |
| 10 | 100000 | 1 | 0.832 | 1.202 | 1.458 | 0.686 | true | true |
| 12 | 1000 | 2 | 0.507 | 3.941 | 0.419 | 4.770 | true | true |
| 12 | 3000 | 3 | 0.539 | 5.566 | 0.457 | 6.558 | true | true |
| 12 | 10000 | 3 | 0.575 | 5.213 | 0.501 | 5.990 | true | true |
| 12 | 30000 | 3 | 0.592 | 5.069 | 0.516 | 5.817 | true | true |
| 12 | 100000 | 3 | 0.597 | 5.029 | 0.521 | 5.759 | true | true |
| -2 | 1000 | 4 | 2.821 | 1.418 | 3.256 | 1.228 | true | true |
| -2 | 3000 | 5 | 3.339 | 1.498 | 3.815 | 1.310 | true | true |
| -2 | 10000 | 6 | 3.555 | 1.688 | 4.088 | 1.468 | true | true |
| -2 | 30000 | 6 | 3.737 | 1.605 | 4.329 | 1.386 | true | true |
| -2 | 100000 | 6 | 3.908 | 1.535 | 4.532 | 1.324 | true | true |
| -6 | 1000 | 1 | 1.948 | 0.513 | 1.825 | 0.548 | true | true |
| -6 | 3000 | 1 | 2.015 | 0.496 | 1.920 | 0.521 | false | true |
| -6 | 10000 | 1 | 2.050 | 0.488 | 1.956 | 0.511 | false | true |
| -6 | 30000 | 1 | 2.068 | 0.484 | 1.972 | 0.507 | false | true |
| -6 | 100000 | 1 | 2.072 | 0.483 | 1.977 | 0.506 | false | true |
| -10 | 1000 | 1 | 1.630 | 0.613 | 1.498 | 0.668 | true | true |
| -10 | 3000 | 1 | 1.676 | 0.597 | 1.559 | 0.641 | true | true |
| -10 | 10000 | 1 | 1.710 | 0.585 | 1.592 | 0.628 | true | true |
| -10 | 30000 | 1 | 1.725 | 0.580 | 1.605 | 0.623 | true | true |
| -10 | 100000 | 1 | 1.732 | 0.577 | 1.611 | 0.621 | true | true |

Pooled over these eight `k` (even variant, `X=100000`): `H_A=15`,
`E_ord=14.943` (ratio `1.004`), `E_phi=15.970` (ratio `0.939`).  At every
checkpoint the pooled ratio is between `0.94` and `1.07`.

All `A`-hits found in the even variant (`QMAX=100000`) are:

```text
k= 2: (73,1103), (311,79903)
k= 6: (211,15667)
k=10: (13,641)
k=12: (239,263), (179,5039), (1259,14387)
k=-2: (3,11), (11,43), (281,683), (1811,17467), (43,43691), (6571,43691)
k=-6: (5,103)
k=-10: (7,1171)
k= 3: none
```

The `k=6` hit `(211,15667)` is exactly the one the old exclusion rule could
not see.  Known larger hits such as `k=6, q=859846489` and
`k=10, q=11184809` lie outside `QMAX` and are not claimed here.

At `X=100000`, `H_A >= 0.5 E_ord` holds for seven of the eight even `k`;
the exception is `k=-6` (`1 >= 1.036` fails, ratio `0.483`).  Against
`E_phi`, all eight pass at `X=100000`, with `k=-6` marginal (`0.506`).
This is bounded numerical evidence, not a proof of any asymptotic.

Two rows need context.  For `k=3` (odd `k`) the even variant has
`H_pair=2` but `H_A=0` at `X=100000`: the two congruence conditions hold,
but `n=2pq` is even and `k` is odd, so the 2-adic condition fails.  The
verified `k=3` solution `4700063497` has three odd prime factors, so a
pair census cannot see it; the `H=0` row is not evidence against
`SignedEquidHypFour`.  For `k=12`, three pairs appear, including the known
`(239,263)`; this is why its `H/E` ratio is well above 1.

## 5. Secondary results: odd `n=pq` (`base=2`)

At `X=QMAX=100000`:

| k | H_A | E_ord | H/E_ord | E_phi | H/E_phi | A-hit pairs (first few) |
|--:|--:|--:|--:|--:|--:|:--|
| 2 | 2824 | 17.899 | 157.773 | 37.679 | 74.949 | (11,31), (19,73), (37,73), (23,89), (37,109), ... (2824 total) |
| 3 | 0 | 1.144 | 0.000 | 1.395 | 0.000 | |
| 6 | 1 | 0.937 | 1.068 | 0.930 | 1.075 | (47,227) |
| 10 | 0 | 0.675 | 0.000 | 0.567 | 0.000 | |
| 12 | 1 | 1.142 | 0.876 | 0.877 | 1.140 | (53,71) |
| -2 | 0 | 5.550 | 0.000 | 6.475 | 0.000 | |
| -6 | 0 | 1.318 | 0.000 | 0.731 | 0.000 | |
| -10 | 2 | 0.933 | 2.144 | 0.863 | 2.318 | (7,23), (67,181) |

For `k=2`, `base^p == 2 (mod q)` always has the solution `p == 1 (mod
ord_q(2))`.  The reciprocal hits are heavily biased because primitive
prime divisors of `2^(p-1)-1` have `q == 1 (mod p-1)`, hence `q == 1 (mod
ord_p(2))`.  The `omega/d` proxy assumes uniformity and is badly wrong here
(`H/E ~ 158`).  This is a **heuristic failure**, not evidence for
`SignedEquidHypFour` (which is the even `n=2pq`, `base=4` setting).  It is
recorded because it is a genuine negative result about the proxy.

For `k=2` this variant also reproduces `341 = 11*31 in A(2)`; `682` fails.

## 6. What this does and does not show

**Does show (VERIFIED FACT, bounded computation):**

- The old "must be completely factored" design was unnecessary and blind:
  the q-major search finds `(k,p,q)=(6,211,15667)` and many other pairs
  without factoring `4^p-k`.
- All listed pairs satisfy both congruence conditions and direct
  `n | 2^n-k` membership; all listed class checks agree with the
  independently computed discrete logs (0 mismatches).
- In this box, `H >= 0.5 E_ord` holds for 7/8 even `k` at `X=100000`; the
  exception is `k=-6`; all 8 pass against `E_phi`, with `k=-6` marginal.
- `341 in A(2)` and `682 notin A(2)`, as expected from the parity split.
- `4700063497 in A(3)`; it has three odd prime factors, so pair censuses
  cannot see it.

**Does not show:**

- No proof of `SignedEquidHypFour` or of any eventual inequality.  The
  checkpoints are finite and the expectation is heuristic.
- No statement about `q > QMAX`; `H` and `omega_p` are truncated.  The
  truncated `E` is a lower-bound proxy, and the ratio can move either way
  when `QMAX` grows.
- No claim that the old census's excluded primes were all hits; only that
  exclusion made hits invisible.
- No unrestricted `k=3` census claim.  The supplied "no solution below
  2e10" note conflicts with the verified `4.7e9` solution unless it is
  restricted to a special shape.

## 7. Files, command, and key console output

Files:

- `census_pairs.py` - self-contained deterministic script (stdlib only).
- `census_pairs.json` - per-`k` checkpoint tables, verified hits, witnesses
  (about 602 KB).
- `CENSUS_NOTES.md` - this report.

Exact run:

```text
python -u research\phase187\computational\census_pairs.py
```

Exit code: `0`.  Runtime: `2.018s` on this machine.

Key console output:

```text
Phase187 corrected pair census: QMAX=100000 KS=[2, 3, 6, 10, 12, -2, -6, -10] checkpoints=[1000, 3000, 10000, 30000, 100000]
precompute done: 9591 odd primes <= 100000 (0.1s)
k=  2 even_2pq: q_sol= 2797 cand=   4463 pairH=    2 AH=   2 E_ord=3.107 E_phi_adm=3.953 (0.07s)
k=  2   odd_pq: q_sol= 9591 cand=  11642 pairH= 2824 AH=2824 E_ord=17.899 E_phi_adm=37.679 (0.171s)
k=  3 even_2pq: q_sol= 3341 cand=   1049 pairH=    2 AH=   0 E_ord=1.196 E_phi_adm=0.873 (0.084s)
k=  3   odd_pq: q_sol= 5547 cand=    927 pairH=    0 AH=   0 E_ord=1.144 E_phi_adm=1.395 (0.182s)
k=  6 even_2pq: q_sol= 3324 cand=   1059 pairH=    1 AH=   1 E_ord=1.498 E_phi_adm=1.046 (0.082s)
k=  6   odd_pq: q_sol= 5547 cand=    971 pairH=    1 AH=   1 E_ord=0.937 E_phi_adm=0.930 (0.185s)
k= 10 even_2pq: q_sol= 3263 cand=   1044 pairH=    1 AH=   1 E_ord=0.832 E_phi_adm=1.458 (0.078s)
k= 10   odd_pq: q_sol= 5418 cand=   1032 pairH=    0 AH=   0 E_ord=0.675 E_phi_adm=0.567 (0.145s)
k= 12 even_2pq: q_sol= 3341 cand=   1015 pairH=    3 AH=   3 E_ord=0.597 E_phi_adm=0.521 (0.079s)
k= 12   odd_pq: q_sol= 5547 cand=   1022 pairH=    1 AH=   1 E_ord=1.142 E_phi_adm=0.877 (0.155s)
k= -2 even_2pq: q_sol= 2792 cand=   4270 pairH=    6 AH=   6 E_ord=3.908 E_phi_adm=4.532 (0.07s)
k= -2   odd_pq: q_sol= 6794 cand=   6116 pairH=    0 AH=   0 E_ord=5.550 E_phi_adm=6.475 (0.176s)
k= -6 even_2pq: q_sol= 3329 cand=    993 pairH=    1 AH=   1 E_ord=2.072 E_phi_adm=1.977 (0.085s)
k= -6   odd_pq: q_sol= 5309 cand=    978 pairH=    0 AH=   0 E_ord=1.318 E_phi_adm=0.731 (0.148s)
k=-10 even_2pq: q_sol= 3249 cand=   1053 pairH=    1 AH=   1 E_ord=1.732 E_phi_adm=1.611 (0.087s)
k=-10   odd_pq: q_sol= 5482 cand=    998 pairH=    2 AH=   2 E_ord=0.933 E_phi_adm=0.863 (0.157s)

Witness checks:
  k=6 2pq (211,15667) n=6611474: q|base^p-k=True p|base^q-k=True class=True A=True
  k=10 2pq (13,641) n=16666: q|base^p-k=True p|base^q-k=True class=True A=True
  k=12 2pq (239,263) n=125714: q|base^p-k=True p|base^q-k=True class=True A=True
  k=2 pq (11,31) n=341: q|base^p-k=True p|base^q-k=True class=True A=True

341 in A(2): True; 682 in A(2): False
a(3)=4700063497 in A(3): True (factor 19*47*5263229, not pair form)
```
