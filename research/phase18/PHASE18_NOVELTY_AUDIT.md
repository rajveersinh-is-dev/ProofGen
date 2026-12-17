# Phase 18 — Novelty Audit

Taxonomy: **1** standard/formalization; **2** known solved family; **3**
reformulation/extraction; **4** candidate-new theorem; **5** candidate-new obstruction;
**6** conditional reduction; **7** finite computational witness; **8** refuted claim.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH. "Not found" means not
> found in the local corpus.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `invTotientFour_le_mainTermFour` / `...Two` | **3** | Elementary term comparison (`ω ≥ 1 ⟹ 1/φ ≤ ω/φ`). |
| `sumInv*_le_main*_add_prefix` | **6** | Finite prefix/split packaging; the split at `B₀` (strict vs non-strict) is the only subtlety, audited by S3. |
| `tendsto_main*_of_eventually_omega*_pos_of_tendsto_sumInvTotient` | **6** | Divergence transfer: eventual non-smoothness + `Σ 1/φ(d_p) = ∞` ⟹ `Main → ∞`. Both inputs remain open. |
| `disjoint_admLe*_filter_gt`, `admLeFour_split` | **5** | Technical splitting lemmas; no mathematical novelty beyond bookkeeping. |

## Computational / research outputs

| Output | Class | Assessment |
|---|---|---|
| Base-2 smoothness hunt (`p ≤ 500000`) | **7** | 85,465 admissible primes; exactly 3 smooth cases, all tiny (`\|2^p − k\| ≤ 5`). Finite evidence only. |
| Primitive-divisor route (S5) | **5** | Fixed-`t` route refuted with explicit bounds; variable-`t` breaks at the discrete-log condition. Structural characterization of `ω(p)=0` proved in prose. |
| ABC feasibility (S4) | **6** | `abc ⇒ P⁺(4^p−k) > p` eventually; Mathlib has PNT (WeakPNT) giving `θ(p) ≤ (6/5)p` eventually, and `UniqueFactorizationMonoid.radical`; formalization estimated 250–400 lines conditional on an `AbcPow10` hypothesis. Riskiest gap: ℤ↔ℕ sign-case plumbing. |
| Red-team divergence statements (S3) | **8** | 3 CONFIRMED as written; false near-variants refuted (dropping `ω>0`/`hω`; `p=B₀` in the tail). |
| Base-2 HD′ divergence data (`X ≤ 10^6`, S2) | **7** | Rigorous `Main_lb` and `S` grow log-log-like with no saturation; `ω₂(p) ≥ 1` throughout except `(5,3)`, `(27,5)`. Finite evidence only. |

## Outcome

**G1–G4: NOT ACHIEVED.** No new seed, no new infinite class, no unconditional
named-conjecture equivalence, no disproof. Phase 18's contribution is packaging: the
divergence clause of `HD′` now splits into two named, independent analytic inputs in
both tracks, with the smoothness side empirically near-vacuous in range.
