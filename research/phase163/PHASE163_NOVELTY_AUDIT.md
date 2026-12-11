# Phase 163 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation; **R** refutation/correction.

> Mathlib: no Perron formula / Dirichlet integral (re-verified);
> kernel bounds + corrected truncated Perron are new in-tree.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `perron_corrected163` | **1** | Corrected truncated Perron, constant 100 (headline). |
| `not_perronHyp157` | **R** | PerronHyp157 false ∀Cp (kernel jump 1/2 at n=N). |
| `exists_mertensReal_abs_le_div_log_rpow_v3_corrected163` | **1** | Unconditional Mertens rate (headline). |

## Outcome

Mertens rate unconditional. Erdős 479 still open (terminal hyps).
