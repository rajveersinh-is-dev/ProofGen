# Phase 157 — Novelty Audit

Taxonomy: **1** formalization; **3** reformulation; **R** refutation (route).

> Mathlib: no Perron formula, no quantitative Wiener–Ikehara,
> no strip `1/ζ` lower-bound API (Phase 157 searches documented).

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `contourErr157_ge` | **R/1** | Proved obstruction: contour error ≳N(logN)^{1/5} ∀T at width 5/4 (headline negative result). |
| `mertensReal_abs_le_contourErr157` | **1** | Conditional contour assembly under named hyps (new). |
| `norm_integral_perronIntegrand157_c_le` | **1** | Rectangle Cauchy bounds for Perron integrand (new). |

## Outcome

Route at width exponent 5/4 refuted for Mertens rate; sharper
width (Phase 158) required. Erdős 479 open.
