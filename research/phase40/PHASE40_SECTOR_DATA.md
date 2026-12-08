# Phase 40 — S2 Sector Data (Erdős Problem 479)

**Label:** [COMPUTED — exact enumeration to $X = 10^7$]

**Deliverables:** `research/phase40/computational/phase40_sector.py`,
`research/phase40/computational/phase40_sector.json`, this file.
No Lean files were edited.

**Reproduce:** `python research\phase40\computational\phase40_sector.py`
from the repo root (standard library only; runtime 25.6 s in the recorded
run, well under the 12-minute budget).

## Definitions

Base $a = 4$ throughout. For an odd prime $p$ let

- $d_p = \operatorname{ord}_p(4)$,
- $j_p = (p-1)/d_p$ (the index of $\langle 4\rangle$ in $\mathbf{F}_p^\times$),
- $P_k$ = admissible primes: odd primes $p \nmid k$ with
  $\operatorname{ord}_p(k) = \operatorname{ord}_p(4)$,
- **$j=2$ sector for $k$:** admissible $p$ with $j_p = 2$, i.e. $2d_p = p-1$.

SectorDensityHyp (as tested here): $\#\{\text{sector } p \le X\} \ge c\,\pi(X)$
eventually, for some $c > 0$. Empirically this is tracked by the ratio
$\#\{\text{sector}\}/\pi(X)$ and by $\sum_{\text{sector}} 1/p$ against
$\log\log X$ (a stable sector density $c$ predicts slope $\approx c$).

$k \in \{36, 18, 10, 6, -30\}$, all admissible $p \le 10^7$. Machinery is reused
from Phase 39 (`phase39_density.py`: sieve, spf factorisation of $p-1$,
`order_mod` reduction); see *Verification* below for the two exactness checks.

## Verdict

**SUPPORTED (ratio → ≥ 0.10).** For every requested $k$, the sector ratio
sector$/\pi(X)$ stays above $0.14$ at $10^5, 10^6, 10^7$ and moves by at most
$0.0011$ over the last decade $10^6 \to 10^7$ (rule fixed in the script before
the run: ratio $\ge 0.10$ at $10^5,10^6,10^7$ and
$|\text{ratio}(10^7)-\text{ratio}(10^6)| \le 0.01$). Worst case is $k=18$:
ratio $0.147433$ at $10^7$. This is finite empirical evidence to $10^7$, not a
proof of the eventual (asymptotic) density statement.

Note the sector is not a thin slice of the admissible set: at $10^7$ the
$j=2$ primes are 75–89% of admissible $p$ per $k$ (Table 2).

## Table 1 — Sector counts per checkpoint

$\pi(10^4)=1229$, $\pi(10^5)=9592$, $\pi(10^6)=78498$, $\pi(10^7)=664579$
(all recomputed and matched to known values).

| $k$ | $X$ | adm | sector | sector/$\pi(X)$ | sector/adm | $\sum_{\rm sector}1/p$ |
|---:|---:|---:|---:|---:|---:|---:|
| 36 | $10^4$ | 495 | 429 | 0.349064 | 0.866667 | 0.598488 |
| 36 | $10^5$ | 3819 | 3273 | 0.341222 | 0.857031 | 0.673900 |
| 36 | $10^6$ | 31267 | 26648 | 0.339474 | 0.852272 | 0.735716 |
| 36 | $10^7$ | 265108 | 226303 | 0.340521 | 0.853626 | 0.788203 |
| 18 | $10^4$ | 242 | 183 | 0.148902 | 0.756198 | 0.321345 |
| 18 | $10^5$ | 1883 | 1426 | 0.148666 | 0.757302 | 0.354510 |
| 18 | $10^6$ | 15296 | 11580 | 0.147520 | 0.757061 | 0.381411 |
| 18 | $10^7$ | 129905 | 97981 | 0.147433 | 0.754251 | 0.404092 |
| 10 | $10^4$ | 290 | 246 | 0.200163 | 0.848276 | 0.584713 |
| 10 | $10^5$ | 2086 | 1799 | 0.187552 | 0.862416 | 0.625079 |
| 10 | $10^6$ | 17139 | 14754 | 0.187954 | 0.860844 | 0.659207 |
| 10 | $10^7$ | 144756 | 124498 | 0.187334 | 0.860054 | 0.688103 |
| 6 | $10^4$ | 272 | 241 | 0.196094 | 0.886029 | 0.310784 |
| 6 | $10^5$ | 2174 | 1925 | 0.200688 | 0.885465 | 0.355813 |
| 6 | $10^6$ | 17584 | 15628 | 0.199088 | 0.888763 | 0.391822 |
| 6 | $10^7$ | 148275 | 131908 | 0.198484 | 0.889617 | 0.422350 |
| −30 | $10^4$ | 260 | 230 | 0.187144 | 0.884615 | 0.304600 |
| −30 | $10^5$ | 2063 | 1761 | 0.183590 | 0.853611 | 0.345083 |
| −30 | $10^6$ | 16887 | 14345 | 0.182744 | 0.849470 | 0.378128 |
| −30 | $10^7$ | 143728 | 121744 | 0.183190 | 0.847044 | 0.406378 |

Full per-checkpoint data (incl. $\sum_{\rm adm}1/p$ and sector reciprocal
share) are in `phase40_sector.json` under `per_k[k].checkpoints`.

## Table 2 — $j$-distribution over admissible $p$ at $X = 10^7$

Categories: $j=2$, $j=4$, $j=6$, odd $j$, other even $j$ (even, not 2/4/6).
Shares sum to 1 over admissible $p$.

| $k$ | $j=2$ share (count) | $j=4$ share | $j=6$ share | odd $j$ | other even |
|---:|---:|---:|---:|---:|---:|
| 36 | 0.853626 (226303) | 0.028241 | 0.069606 | 0 | 0.048527 |
| 18 | 0.754251 (97981) | 0.131103 | 0.047358 | 0 | 0.067288 |
| 10 | 0.860054 (124498) | 0.037574 | 0.054070 | 0 | 0.048302 |
| 6 | 0.889617 (131908) | 0.025493 | 0.041565 | 0 | 0.043325 |
| −30 | 0.847044 (121744) | 0.044334 | 0.054534 | 0 | 0.054088 |

Odd $j$ is **structurally 0** for base 4: $4^{(p-1)/2} \equiv (4|p) = 1 \pmod p$,
so $d_p \mid (p-1)/2$ and $j_p$ is always even. Per-checkpoint distributions
are in the JSON. For reference, over *all* odd primes at $10^7$ (664578
primes): $j=2$: 372986 (0.561237), $j=4$: 62099 (0.093441), $j=6$: 66251
(0.099689), odd: 0, other even: 163242 (0.245633).

## Table 3 — Sector reciprocal sum vs $\log\log X$ (fit over $10^4$–$10^7$)

| $k$ | slope | intercept | $R^2$ | slope − final ratio | last local slope ($10^6\!\to\!10^7$) | ratio change $10^6\!\to\!10^7$ |
|---:|---:|---:|---:|---:|---:|---:|
| 36 | 0.338967 | −0.154232 | 0.999997 | −0.001554 | 0.340490 | +0.001047 |
| 18 | 0.147862 | −0.006886 | 0.999994 | +0.000429 | 0.147135 | −0.000087 |
| 10 | 0.184857 | +0.173920 | 0.999915 | −0.002477 | 0.187451 | −0.000620 |
| 6 | 0.199259 | −0.131420 | 0.999972 | +0.000776 | 0.198044 | −0.000604 |
| −30 | 0.181781 | −0.099064 | 0.999995 | −0.001409 | 0.183266 | +0.000446 |

Each fit slope agrees with the final sector ratio to within 0.0025, and each
local slope is stable across the three decades — consistent with a positive
sector density $c_k$ equal to the limiting ratio. Worst $k$ by final ratio:
18 (0.147433).

## Verification (all exact, no sampling)

1. **Sector membership — every $j_p=2$ prime.** Sector membership was
   re-verified directly for **all 372986** odd primes $p \le 10^7$ with
   $j_p = 2$ (a superset of every per-$k$ sector prime counted; the union of
   the five per-$k$ sector sets has 322944 primes). For each such $p$, with
   $d=(p-1)/2$: `pow(4, d, p) == 1` and `pow(4, d/q, p) != 1` for every prime
   $q \mid d$ (from the factorisation of $p-1$), plus an independent
   `order_mod(4, p, fac(p-1)) == (p-1)/2` recomputation. **Result: 372986
   pass, 0 failures.**

   *Correction to the task parenthetical:* the literal check
   `pow(4, (p-1)/2, p) == p-1` can never hold for base 4 at an odd prime,
   because $(4|p)=1$, so Euler gives `pow(...) == 1` (count of primes with
   `pow == p-1`: **0**, recorded in the JSON). The condition verified above
   (`pow == 1` with `pow != 1` at every $d/q$) is the correct exact
   characterisation of $\operatorname{ord}_p(4) = (p-1)/2$.
2. **Admissibility shortcut vs Phase 39 method.** The enumeration tests
   $\operatorname{ord}_p(k)=d_p$ by $k^{d_p}\equiv1$ and
   $k^{d_p/q}\not\equiv1$ for all primes $q\mid d_p$. This was compared
   against the full Phase 39 `order_mod(k, p, fac(p-1))` computation for all
   78497 odd primes $p \le 10^6$ × 5 values of $k$ = 392485 pairs:
   **0 mismatches**.
3. **Cross-validation vs Phase 39 (exact).** Admissible counts agree
   **exactly** with `phase39_density.json` for every $k$ at all seven
   Phase-39 checkpoints ($10^3, 10^4, 5\!\cdot\!10^4, 10^5, 2\!\cdot\!10^5,
   5\!\cdot\!10^5, 10^6$), and $\sum_{\rm adm}1/p$ matches with max abs
   difference $0.0$ per $k$ (all values recorded in the JSON under
   `cross_validation_phase39`). $\pi(X)$ was also matched at all checkpoints.
4. **Known $\pi$ values:** $\pi(10^4)=1229$, $\pi(10^5)=9592$,
   $\pi(10^6)=78498$, $\pi(10^7)=664579$ — all match.

## Caveats

- Results are exact finite enumerations to $10^7$; *SectorDensityHyp* is an
  eventual/asymptotic statement, so "SUPPORTED" here means the computed
  ratios show a stable positive density (≥ 0.147 for all five $k$) with no
  decline over $10^4$–$10^7$, not a proof for all large $X$.
- $k=6$ was absent from Phase 20; its Phase 39 counts are the recomputed
  ones, and they are reproduced exactly here.
