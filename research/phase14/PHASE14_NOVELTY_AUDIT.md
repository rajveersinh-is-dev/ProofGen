# Phase 14 — Novelty Audit

Taxonomy: **1** standard/formalization; **2** known solved family; **3** reformulation;
**4** candidate-new theorem; **5** candidate-new obstruction; **6** conditional reduction;
**7** finite computational witness; **8** refuted claim.

> Search caveat: no web search (HTTP 402) and no MathSciNet/zbMATH access. "Not found"
> means not found in the local corpus.

| Result | Class | Assessment |
|---|---|---|
| `coherent_pool_mem_A` | **3/6** | A special case of the Phase 10 network criterion in subset-product form; the formalization is the contribution. No new existence. |
| `finite_pool_of_ne_two_pow` | **3** | Contrapositive of the Phase 13 homogeneity-rigidity core; makes explicit that infinite coherent families need `E → ∞`. |
| `dvd_c_mul_c_sub_one_of_mem_sq` | **5** | Signed-pair obstruction for square targets: `pq ∈ A(c²)` and `2^p ≡ c (mod q)` force `q ∣ c(c−1)`. Not found in the local corpus; elementary. |
| `dvd_c_mul_c_add_one_of_mem_sq` | **5** | Same with the opposite sign (and `q ≠ 2`). |
| `phase14_coherent_search.json` | **7** | Finite search: max coherent size 3, max `n` 86555 for `E ≤ 120`. |
| `D(X)` growth data | **7** | Finite proxy: increments comparable to `log log X`; heuristic only. |

## Outcome

**G1–G4: NOT ACHIEVED.** No new seed, no new infinite class, no named-conjecture
equivalence, no disproof. Phase 14 is a documented failure with kernel-checked criteria and
obstructions. The two signed-pair obstructions are the only class-5 items; they are
elementary but structurally new in the local corpus.
