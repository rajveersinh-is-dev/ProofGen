# Phase 17 — Novelty Audit

Taxonomy: **1** standard/formalization; **2** known solved family; **3**
reformulation/extraction; **4** candidate-new theorem; **5** candidate-new obstruction;
**6** conditional reduction; **7** finite computational witness; **8** refuted claim.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH. "Not found" means not
> found in the local corpus.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `not_dvd_ordFour_of_gt` / `not_dvd_ordTwo_of_gt` | **3** | Redundancy of the reduced-count filter; elementary size argument. |
| `omegaFour_eq_zero_iff_smooth` / `omegaTwo_...` | **3/5** | Smoothness reformulation of the degeneracy case; the `hN` hypothesis is load-bearing (counterexample `p=3,k=64`). |
| `mainTerm*_le_err*_of_nu*_eq_zero` | **3** | One-line corollary of the proved orthogonality bound. |
| `bounded_main*_of_bounded_hits` | **5** | Necessity packaging: bounded hits + half-error ⟹ bounded main sum. Shows `HDPrimeHalf`'s divergence clause cannot be dropped. |

## Computational / research outputs

| Output | Class | Assessment |
|---|---|---|
| Smoothness hunt (`p ≤ 200000`) | **7** | 31,256 admissible primes; exactly one smooth case (`k=10,p=3`). Finite evidence for `ω(p) ≥ 1` eventually in range. |
| Zsigmondy route (S5) | **5** | [PROVED] structural characterization of `ω(p)=0` (all odd prime divisors type A); fixed-`t` primitive-divisor route refuted with explicit bounds; variable-`t` route breaks at the discrete-log condition. |
| Red-team statements (S3) | **8** | 4 CONFIRMED as written; the two nearby false variants identified (`hN` dropped; `C=S` without factor 2). |
| `PHASE17_SMOOTH_VALUES_THEORY.md` (S4) | **6** | Eventual `ω(p) ≥ 1` is OPEN unconditionally, CONDITIONAL on `abc` (proved implication), HEURISTIC true; no unconditional subfamily in `K_remaining`. |
| HD′ divergence extension (`X ≤ 10^6`) | **7** | Rigorous `Main_lb` grows log-log-like; `ω(p) ≥ 1` throughout range except `k=10,p=3`. Finite evidence only. |

## Outcome

**G1–G4: NOT ACHIEVED.** No new seed, no new infinite class, no unconditional
named-conjecture equivalence, no disproof. Phase 17's contribution is a verified
reformulation (degeneracy = smoothness) plus strong finite evidence that smoothness is
rare, and a proved structural analysis showing the primitive-divisor route cannot supply
`ω(p) ≥ 1` infinitely often unconditionally.
