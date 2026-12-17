# Phase 69 — Odd Product Assembly Proved

**Outcome: FAILED to achieve G1–G4. No infinitude proved.**
Phase 69 assembles the per-prime steps over `Fcyc`: for squarefree
`m, n` and `k` satisfying the odd-prime valuation hypothesis
`hr` (∀ odd prime `q ∣ lcm(m,n)`, some odd prime `r₀` has
`q ∤ v_{r₀}(k)`),
`[K_{m,n} : Fcyc] = d₂ · ∏_{q odd, q∣l} q^(1+[q∣gcd(m,n)])`,
where `d₂` is the 2-step finrank over `Fcyc⟮α^e₂, β^e₂⟯`,
`e₂ = 2l/2^s`, `s = (2l).factorization 2` — no closed form for
`d₂` is claimed (G7 is Phase 70). The odd product is identified
arithmetically: `∏ q^(1+[q∣gcd]) = oddPart(l) · oddPart(gcd)`.

Method: Bézout compositum over prime powers dividing `2l`
(Phase 63) with exponent gcd = 1 (`gcd_two_mul_lcm_exponents_eq_one`
via `exists_sum_mul_eq_gcd`); odd steps by Phase 68; 2-step
degree a power of 2 (`finrank_two_step_dvd_pow_two`, two D1 steps
via the generalized `finrank_adjoin_radical_dvd`), hence coprime
to all odd step degrees; product split by `Finset.mul_prod_erase`;
KMN transport by `adjoin_fcyc_alphaK_betaK_eq_top`.

Computational support [VERIFIED within bound, evidence only]:
exhaustive arithmetic census (squarefree m,n ≤ 500, 93,636 pairs)
confirms the product identity and Bézout gcd = 1 with zero
counterexamples (`research/phase69/computational/arith_check.py`).

Remaining: 2-part closed form (G7–G8), full closed form
`[K_{m,n}:ℚ] = φ(2l)·l_odd·gcd_odd·d₂`, PIT (deepest blocker).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase69OddProduct.lean`)

- `finrank_adjoin_radical_dvd`: generalized D1 order divides N.
- `exists_sum_mul_eq_gcd`: Finset Bézout for naturals.
- `prod_odd_primeFactors_erase_two_eq`: odd-product arithmetic
  identity (odd parts of lcm and gcd).
- `gcd_two_mul_lcm_exponents_eq_one`: Bézout exponents over
  primeFactors(2l) have gcd 1.
- `finrank_two_step_dvd_pow_two`: d₂ divides `2^(2s)`.
- `adjoin_fcyc_alphaK_betaK_eq_top`: `Fcyc⟮α,β⟯ = ⊤`.
- `finrank_fcyc_KMN_eq_d2_mul_odd_prod` (headline): assembly.

Audit total: **988 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8858 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (replayed).
- Axiom audit: **exit 0**, **988** declarations, **0** non-standard
  (token-parsed; `sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase69_verify_suite.py`: **exit 0**, `PASS` (13 checks, chains
  to Phase 17).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; `d₂` closed
  form; full degree closed form; PIT; continuation.

## 5. Honest assessment

The odd part of the degree formula is now closed:
`[K_{m,n}:Fcyc]_odd = l_odd · gcd(m,n)_odd` under squarefree +
`hr`. What remains is genuinely the 2-part (finite test, G7–G8)
and then the analytic wall (PIT/continuation), which no amount
of Kummer algebra removes.

## 6. Recommendation

Commit Phase 69. Next: G7–G8 2-part tests for `d₂`.
