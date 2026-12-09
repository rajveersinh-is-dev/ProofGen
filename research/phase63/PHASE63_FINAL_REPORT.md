# Phase 63 — G5 Infrastructure (Bézout Compositum + Coprime Product)

**Outcome: FAILED to achieve G1–G4. No infinitude proved.** Phase 63
builds the prime-power decomposition infrastructure for the degree
closed form: for `α, β ≠ 0` and exponents `e i` with Bézout
combination `∑ uᵢeᵢ = 1`, `F⟮α,β⟯` is the compositum of the steps
`F⟮α^(eᵢ), β^(eᵢ)⟯` (generators recovered as products of `zpow`
factors); with pairwise coprime step degrees the finrank is the
product (iterated `LinearDisjoint.finrank_sup` /
`of_finrank_coprime`). Remaining for the closed form: the pairing
count `d_q = |⟨[a₁],[a₂]⟩|` per prime power (G5 proper, via the
Galois annihilator count), odd-part evaluation via `ℚ`-valuations
(G6 now available), and the 2-part tests (G7–G8). PIT remains the
deepest blocker.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (new file `Phase63Pairing.lean`)

- `finrank_sup_finset_eq_prod`: coprime finrank product over a
  finite sup of intermediate fields.
- `adjoin_pair_eq_sup_pow`: Bézout compositum for two generators.
- `finrank_adjoin_pair_eq_prod`: combined product formula.

Audit total: **964 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8846 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **964** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase63_verify_suite.py`: **exit 0**, `PASS` (chains to Phase 17).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; pairing count,
  2-part, closed form; PIT; continuation.

## 5. Honest assessment

The decomposition reduces `[K_{m,n}:Fcyc]` to the per-prime-power
degrees `d_q` with pairwise coprime values. Computing `d_q` is the
remaining algebraic content: for odd `q` (squarefree scope) the
Kummer pairing count over `F = ℚ(ζ_{2l})`, reduced by G6 to
`ℚ`-valuations; for `q = 2` the finite quadratic tests of §4.6.

## 6. Recommendation

Commit Phase 63. Next: G5 pairing count (odd squarefree case) or
G7 2-part tests.
