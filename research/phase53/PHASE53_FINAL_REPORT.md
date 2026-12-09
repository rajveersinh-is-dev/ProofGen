# Phase 53 — Prime-Ideal Euler Product for `dedekindZeta` Proved

**Outcome: FAILED to achieve G1–G4. No infinitude proved.** Phase 53
pursued the analytic PIT/local-factor route from the Phase 46 roadmap
and completed its Euler-product step: for `Re s > 1`,

`ζ_K(s) = ∏'_{𝔭} (1 − N𝔭^{−s})^{-1}` over the height-one spectrum,

is now kernel-verified in Lean (`Phase53LocalFactor.lean`, 21 new
theorems). Continuation/nonvanishing remain open exactly as scoped
in Phase 44, so PIT and Erdős 479 remain open.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results

- `localFactor_eq`: `∑'_e a(p^e)(p^e)^{-s} = ∏_{𝔭∣p}(1−N𝔭^{-s})^{-1}`
  (counting equiv `idealEquivExp`, pi-type HasSum by Finset induction,
  sigma-fiber regrouping).
- `dedekindZeta_eq_eulerProduct_primeIdeals`: global product over
  `HeightOneSpectrum` via `Multipliable.tprod_sigma'`,
  norm-comparison multipliability (`multipliable_one_add_of_summable`),
  and `primeIdealsEquiv` (sigma type ≃ height-one spectrum).

Audit total: **897 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8800 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **897** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase53_verify_suite.py`: **exit 0**, `PASS` (9 records).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; `ζ_K` continuation
  or nonvanishing (the Euler product is proved only for `Re s > 1`,
  where the series converges absolutely); PIT; `K_{m,n}` construction.

## 5. Honest assessment

This is the right kind of progress: a proved identity on the only
remaining viable route to infinitude in this program, replacing the
Phase 46 rational-prime-only product with the genuine prime-ideal
Euler product. But the hard analytic core identified in Phase 44 —
quantitative ideal-counting error / continuation — is untouched and
remains the blocker. Finite adjoin/T_k experiments (Phases 48–52)
and this analytic step together map the problem's boundary sharply:
elementary iteration does not propagate, and the analytic route
needs an input Mathlib does not yet have.

## 6. Recommendation

Commit Phase 53. Next steps on this route are multi-phase research:
quantitative `ψ_K` error terms or a theta-functional-equation
continuation for `ζ_K` (Phase 44 roadmap (ii)), then nonvanishing,
`Λ_K`/Wiener–Ikehara, PIT(`K_{m,n}`), plus the `K_{m,n}` construction
with its one new Kummer–Dedekind lemma (Phase 46 S1).
