# Phase 20 — Novelty Audit

Taxonomy: **1** standard/formalization; **3** reformulation/extraction;
**5** candidate-new obstruction; **6** conditional reduction; **8** refuted claim.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `AbcConjecture` def | **3** | Faithful rpow statement (∀ε>0). |
| `abcConjecture_imp_abcPow10` | **6** | Conditional reduction rpow→integer form at ε=1/10; the only unproved input is abc itself. |
| `omegaFour_pos_eventually_of_abcConjecture` | **6** | Full-abc ⇒ eventual non-smoothness, composed from Phase 19. |
| `ten_log_two_lt`, `not_exists_primorial_le_exp_of_lt_one`, `no_primorial_constant_for_base_two` | **5/8** | Formalized obstruction: the primorial+abc route *cannot* work in base 2 (constant incompatibility with PNT). Base 4 is minimal. |
| `inv_le_invTotientFour/Two` + sum/tendsto reductions | **6** | `Σ1/p` divergence ⟹ `Σ1/φ(d_p)` divergence, both tracks; elementary but new packaging. |
| `tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour` | **6** | End-to-end conditional chain (abc + reciprocal divergence ⟹ Main→∞). |

## Computational / research outputs

| Output | Class | Assessment |
|---|---|---|
| S3 reciprocal attack (`X ≤ 10^6`, 10 tracks) | **7/8** | `Σ_{P_k}1/p` slopes 0.19–0.40 (R²≥0.9996); bounded-index `(p−1)/d_p≤10` carries 94–98% of S; fixed-AP-inside-P_k and one-prime-per-order routes refuted computationally. Verdict NEEDS-CHEBOREV. |
| S1 rpow audit | **1** | Scratch-compiled bridge; `Real.rpow_mul_natCast` identified as cleanest route. |
| S2 base-2 port audit | **5/8** | Independent confirmation of the constant failure (see Lean obstruction lemmas). |

## Outcome

**G1–G4: NOT ACHIEVED.** Phase 20 contributes: (i) the abc hypothesis now
matches the named conjecture exactly; (ii) a proved impossibility barrier
for the base-2 primorial route; (iii) divergence reduced to reciprocal-prime
divergence in both tracks.
