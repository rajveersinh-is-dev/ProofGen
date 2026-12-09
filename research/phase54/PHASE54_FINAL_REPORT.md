# Phase 54 — `K_{m,n}` Constructed in Lean; Galois Proved

**Outcome: FAILED to achieve G1–G4. No infinitude proved.** Phase 54
executed steps (1)–(2) of the Phase 46 S1 `K_{m,n}` roadmap:
the ℂ-adjoin construction is formalized with all generator root
laws, integrality, the `NumberField` instance, the internal
cyclotomic subfield packaging with finrank tower formula, and
`IsGalois ℚ (KMN m n k)`. The splitting characterization (relative
Kummer–Dedekind) and degree closed form remain open, as do PIT
and continuation.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (appended to `Phase53LocalFactor.lean`)

- `KMN m n k = ℚ(ζ_{2l}, 4^{1/(2m)}, k^{1/(2n}))` in `ℂ`
  (`exp_log_div_pow`, `zetaC_prim`, `alphaC_pow`, `betaC_pow`).
- `numberField_KMN`; internal `zetaK`/`alphaK`/`betaK`, `Fcyc`.
- `isCyclotomicExtension_fcyc`, `finrank_fcyc = φ(2l)`,
  `finrank_KMN_eq` (tower formula).
- `splits_minpoly_radical`, `isGalois_of_splits`, `isGalois_KMN`.

Audit total: **912 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8814 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **912** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase54_verify_suite.py`: **exit 0**, `PASS` (9 records, chains to Phase 17).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; the splitting
  characterization `splitCompletely (KMN) p ↔ Level(p)`; the degree
  closed form; PIT; `ζ_K` continuation/nonvanishing.

## 5. Honest assessment

Items (i) and (ii) of the Phase 46 `K_{m,n}` audit are now discharged
in Lean: the field exists, is a number field, contains its
cyclotomic subfield with the expected degree, and is Galois — so
Phase 45 isolation applies to it verbatim once PIT(`K_{m,n}`) is
available as a hypothesis. The remaining work on this route is
exactly itemized in the audit: Lemma R (relative Kummer–Dedekind,
the one genuinely new lemma, ~250–400 lines), conductor finiteness,
residue-field glue, and the degree computation (G4–G8). None of it
is short, and PIT additionally needs the analytic continuation
input that Mathlib lacks.

## 6. Recommendation

Commit Phase 54. Next concrete steps: Lemma C1 (conductor
denominators, ~50–80 lines, low risk) and the ℤ/p power criterion +
residue-field glue (G3, low risk), then Lemma R. In parallel, the
continuation input (Phase 44 roadmap (ii)) remains the deepest
blocker for the whole route.
