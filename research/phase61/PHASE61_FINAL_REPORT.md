# Phase 61 — Lemma D1 Proved (Single-Generator Degree)

**Outcome: FAILED to achieve G1–G4. No infinitude proved.** Phase 61
discharges gap G4 of the Phase 46 audit: for `α^N = a` with a
primitive `N`-th root `η ∈ F`,
`[F⟮α⟯ : F] = min{t > 0 : ∃ x ∈ F, x^N = a^t}` — the order of
`[a]` in `Fˣ/(Fˣ)ᴺ`. Proof: `α^(minpoly degree) ∈ F` via
`coeff₀ = ±∏roots` of the split minpoly (roots `α·η^i`), and
minimality via `minpoly ∣ X^t - Cx`; the identification
`α^t ∈ F ⟺ a^t` an `N`-th power uses `η ∈ F`. This is the
foundation for the degree closed form; the two-generator pairing
(G5: coprime prime-power decomposition + Kummer pairing count),
odd injectivity (G6), and 2-part tests (G7–G8) remain, as do PIT
and continuation.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (new file `Phase61Degree.lean`)

- `exists_algebraMap_eq_pow_of_exists_pow`: `a^t = x^N` in `F` ⟹
  `α^t ∈ F` (root-of-unity adjustment by `η`).
- `exists_algebraMap_eq_pow_minpoly`: `α^d ∈ F` for
  `d = deg(minpoly)` (split minpoly, roots `α·η^i`,
  `Splits.coeff_zero_eq_prod_roots_of_monic`, multiset induction).
- `finrank_adjoin_radical` (**Lemma D1**): degree = least such `t`.

Audit total: **960 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8842 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **960** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase61_verify_suite.py`: **exit 0**, `PASS` (chains to Phase 17).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; two-generator
  degree (G5), odd injectivity (G6), 2-part (G7–G8), degree closed
  form; PIT; continuation.

## 5. Honest assessment

D1 reduces each single radical step's degree to a power-membership
test in the base field. For `K_{m,n}` the remaining work is the
two-generator pairing over `Fcyc` (odd part via G6 injectivity to
`ℚ`-valuations, 2-part via quadratic-subfield tests for the small
finite list of Phase 43 §3.4). PIT/continuation remains the deepest
blocker regardless.

## 6. Recommendation

Commit Phase 61. Next: G6 odd injectivity or G5 pairing, per
audit estimates.
