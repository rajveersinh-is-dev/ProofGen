# Phase 19 — Conditional ABC Bridge: Final Report

**Outcome: FAILED to achieve G1–G4.** No fixed `k ∈ K_remaining` was proved
infinite. Phase 19 delivered exactly its mandate: a **kernel-checked
conditional** proof that abc (in the integer-power ε = 1/10 form `AbcPow10`)
implies eventual non-smoothness. `AbcPow10` is an open hypothesis, not a
theorem, and nothing here is unconditional.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` is byte-identical.

## 2. Kernel-checked Lean results (new module `Phase19ABC.lean`)

1. `AbcPow10` — abc at ε = 1/10, integer-power form
   (`c^10 ≤ C₀·rad(a·b·c)^11` for coprime `a+b=c`), radical =
   `UniqueFactorizationMonoid.radical`.
2. `radical_four_pow` — `rad(4^p) = 2`.
3. `radical_le_primorial_of_smooth` — smoothness ⟹ `rad ≤ primorial p`.
4. `exists_primorial_le_exp` — eventual `primorial p ≤ exp((6/5)p)` from PNT
   (`Nat.tendsto_log_primorial_div_atTop`); Mathlib has no explicit
   θ-bound with constant `< log 4`, so this extraction was necessary.
5. **`omegaFour_pos_eventually_of_abcPow10`** — for fixed `k ≠ 0`,
   `AbcPow10` ⟹ ∃ P₀, ∀ admissible `p ≥ P₀`, `0 < omegaFour k p`.
   Proof: gcd-divided coprime triple (S5 fix), radical bounds, log
   contradiction with `δ = 10 log 4 − 66/5 ≈ 0.6629 > 0`.

Audit total: **451 declarations**, all standard axioms.

## 3. Programme results (5 subagents, all landed)

- **S1 statement design:** both abc forms compile-checked in scratch;
  `AbcPow10` recommended; riskiest gap identified = ℤ smoothness conversion
  (discharged in the final file).
- **S2 radical/primorial API:** all wrappers scratch-verified; missing-name
  list supplied (`Nat.radical` does not exist; ℕ ≤-form of radical-mul, etc.).
- **S3 paper proof:** abc ⟹ non-smoothness for all `k ≠ 0`, both signs;
  `k=0` excluded (counterexample `4^p`); rpow bridge isolated as paper-only.
- **S4 theta API:** PNT extraction compiled; explicit-constant θ-bounds
  absent from Mathlib (only `θ x ≤ log 4 · x`, no margin).
- **S5 red team:** naive triple **REFUTED** (never coprime for even `k`);
  gcd-divide fix endorsed with constants unchanged; `abc ⇒ HDPrimeHalf`
  flagged as a scope error (divergence + error clause are separate inputs).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8314 jobs)`.
- Axiom audit: **exit 0**, **451** declarations, **0** non-standard axioms;
  all four Phase 19 theorems on `[propext, Classical.choice, Quot.sound]`.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase19_verify_suite.py`: **exit 0**, `PASS` (14 records, 0 failures).

## 5. WHAT IS NOT PROVED

- Erdős Problem 479 for any `k ∈ K_remaining`.
- `AbcPow10` itself, and full abc. The formalized implication starts at
  `AbcPow10`; the bridge from the rpow conjecture is paper-only (S3).
- Eventual non-smoothness unconditionally (either track; base-2 `omegaTwo`
  analogue not formalized).
- Reciprocal-totient divergence `Σ 1/φ(d_p) = ∞` (either track).
- The error clauses of `HDPrimeHalf` / `HDPrimeHalfTwo` — abc does not
  supply them (S5).
- The master supply in either track; any nested-tower gcd supply.
- Any priority claim beyond the qualified local-corpus search.

## 6. Honest assessment

Combined with Phases 17–18, the analytic route now has every *structural*
link kernel-checked: dichotomy (ω=0 iff smooth), divergence transfer
(ω≥1 + Σ1/φ=∞ ⟹ Main→∞), and — new in Phase 19 — `AbcPow10 ⇒ ω≥1`
eventually. The remaining open inputs are exactly: abc/`AbcPow10`,
reciprocal-totient divergence, and equidistribution. That is a complete
conditional map of the difficulty, conditional on a major open conjecture
for one of the three inputs. It is not a proof of Erdős 479.

## 7. Recommendation

Next: (1) port the Phase 19 argument to base 2 (`omegaTwo` version);
(2) formalize the rpow bridge `AbcConjecture ⇒ AbcPow10` so the hypothesis
matches the named conjecture; (3) attack reciprocal-totient divergence via
the small-order subsequence; (4) commit Phases 10–19.
