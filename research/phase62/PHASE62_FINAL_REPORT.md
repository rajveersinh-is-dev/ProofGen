# Phase 62 — Odd Injectivity (G6) Proved

**Outcome: FAILED to achieve G1–G4. No infinitude proved.** Phase 62
discharges gap G6: for odd prime `q ∣ N`, if `a ∈ ℚˣ` is a `q`-th
power in `F = ℚ(ζ_N)` then it is a `q`-th power in `ℚ`. Proof by
contradiction: `E = ℚ(x)`, `x^q = a` has `[E:ℚ] = q` (minpoly
degree `≤ q`, and `a^(deg)` a `q`-th power in `ℚ` by the
split-minpoly coefficient argument, forcing `deg = q` by the
`sInf`/order argument); `E/ℚ` Galois since `F/ℚ` is abelian
cyclotomic; the degree-`q` minpoly splits in `E` with all roots
`x·ζq^i`, hence `ζq ∈ E`; but `[ℚ(ζq):ℚ] = q-1 ∣ q` is false for
odd prime `q`.

This reduces odd-part power tests in `Fcyc` to `ℚ`-valuations
(the input G5's pairing needs). Remaining: G5 pairing, G7–G8
2-part tests, closed form, PIT, continuation.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (new file `Phase62Injectivity.lean`)

- `exists_pow_eq_of_cyclotomic` (**G6**): odd prime `q ∣ N`,
  `a` a `q`-th power in any `{N}`-cyclotomic `F/ℚ` ⟹ `q`-th power
  in `ℚ`.

Audit total: **961 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8844 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **961** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase62_verify_suite.py`: **exit 0**, `PASS` (chains to Phase 17).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; G5 pairing,
  G7–G8 2-part, closed form; PIT; continuation.

## 5. Honest assessment

Odd-part degree computations over `Fcyc` now reduce to rational
valuations. The remaining degree work is the two-generator
pairing count (G5) and the finite 2-part test list (G7). PIT
remains the deepest blocker regardless.

## 6. Recommendation

Commit Phase 62. Next: G5 pairing or G7 2-part tests.
