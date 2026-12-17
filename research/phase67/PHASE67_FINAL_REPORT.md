# Phase 67 — Odd Evaluation over ℚ Proved

**Outcome: FAILED to achieve G1–G4. No infinitude proved.** Phase 67
evaluates the odd prime power tests over `ℚ`: `v₂(4)=2`,
`v_r(4)=0` (odd `r`); `4^e` is a `q`-th power (`q` odd prime) iff
`q∣e`; given an odd prime `r₀∣k` with `q∤v_{r₀}(k)`, `k^e` is a
`q`-th power iff `q∣e`; dependence `k^e₂=c^q(4^e₁)^i` forces
`q∣e₂` (at `r₀`), and `4^e₁=c^q(k^e₂)^i` forces `q∣e₁∨q∣e₂`.
Via G6 descents (Phase 66) these are the dependence conditions
over `Fcyc` for `a₁=4^{l/m}`, `a₂=k^{l/n}`. Remaining: the odd
product assembly (`∏d_q = l_odd·gcd_odd` for squarefree `m,n`
and the five downstream `k`), 2-part tests, closed form, PIT.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (new file `Phase67OddProduct.lean`)

- `padicValRat_two_four`, `padicValRat_four_eq_zero`.
- `exists_pow_four_pow_iff`, `exists_pow_k_pow_iff`.
- `dvd_of_depends_k_four`, `dvd_of_depends_four_k`.

Audit total: **979 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8854 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **979** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase67_verify_suite.py`: **exit 0**, `PASS` (chains to Phase 17).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; odd product,
  2-part, closed form; PIT; continuation.

## 5. Honest assessment

For squarefree `m,n` and odd prime `q∣l`, the case analysis of
Phase 43 §3.3 now has all valuation inputs in Lean:
`q∣l/m`, `q∣l/n` patterns (via `Nat.factorization` of lcm) give
`d_q = q^{1+[q∣gcd(m,n)]}` per prime. Assembly of the product
`l_odd·gcd_odd` and the 2-part remain. PIT is still the blocker.

## 6. Recommendation

Commit Phase 67. Next: odd product assembly.
