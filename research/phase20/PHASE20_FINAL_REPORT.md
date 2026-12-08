# Phase 20 — RPow Bridge + Base-2 Obstruction + Reciprocal Reduction: Final Report

**Outcome: FAILED to achieve G1–G4.** No fixed `k ∈ K_remaining` was proved
infinite. Phase 20 closed the gap between the *named* abc conjecture and
Phase 19's integer-power hypothesis, proved the base-2 primorial route
impossible, and reduced reciprocal-totient divergence to reciprocal-prime
divergence in both tracks.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` is byte-identical.

## 2. Kernel-checked Lean results (new module `Phase20AbcBridge.lean`, 12 theorems)

1. `abcConjecture_imp_abcPow10` — full rpow abc ⟹ `AbcPow10`
   (ε = 1/10 specialization; `Real.rpow_mul_natCast`).
2. `omegaFour_pos_eventually_of_abcConjecture` — full abc ⟹ eventual
   non-smoothness (base 4), by composing with Phase 19.
3. `ten_log_two_lt` — `10·log 2 < 66/5`.
4. `not_exists_primorial_le_exp_of_lt_one` — PNT excludes every constant
   `c < 1` for eventual `primorial p ≤ exp(c·p)`.
5. `no_primorial_constant_for_base_two` — the exact constant base 2 would
   need, `(11/10)c < log 2`, is incompatible with PNT. **The port is
   impossible via this route; base 4 is minimal.**
6. `inv_le_invTotientFour` / `inv_le_invTotientTwo` — `1/p ≤ 1/φ(d_p)` on
   admissible primes.
7. `tendsto_sumInvTotient*_of_tendsto_sumInvPrime*` (both tracks) —
   `Σ_{P_k} 1/p = ∞` ⟹ `Σ 1/φ(d_p) = ∞`.
8. `tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour` —
   abc + reciprocal-prime divergence ⟹ `Main → ∞` (base 4).

Audit total: **463 declarations**, all standard axioms.

## 3. Programme results (3 subagents)

- **S1 rpow audit:** bridge scratch-compiled independently; recommends
  keeping `AbcPow10` as the consumed hypothesis (weakest ⇒ strongest
  conditional), adding the named conjecture + bridge for fidelity. Adopted.
- **S2 base-2 port audit:** independent constant computation —
  `δ₂ = 10 log 2 − 66/5 < 0`; abc is consistent with p-smooth `2^p − k`, so
  the statement needs a different (unknown) argument, not a port. Matches
  the formalized obstruction in §2.5.
- **S3 reciprocal attack:** to `X = 10^6` over all ten Phase 17/18 tracks
  (counts match exactly, S to <5×10⁻⁷), `Σ_{P_k} 1/p` has log-log slopes
  0.19–0.40 (`R² ≥ 0.9996`); densities stable at 0.195–0.398. Divergence is
  driven by **bounded index** `(p−1)/d_p ≤ 10` primes (94–98% of S) — an
  Artin-type condition, not elementary; fixed-order/small-order subsequences
  are finite or saturating (slopes ≤0.15), and no fixed AP lies inside `P_k`
  (refuted computationally). Verdict: **[NEEDS-CHEBOREV]** — positive lower
  density at all Kummer levels plus a large-ℓ tail bound; Chebotarev is
  absent from Mathlib (0 hits). Reduction proved, divergence OPEN.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8316 jobs)`.
- Axiom audit: **exit 0**, **463** declarations, **0** non-standard axioms.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase20_verify_suite.py`: **exit 0**, `PASS` (48 records, 0 failures).

## 5. WHAT IS NOT PROVED

- Erdős Problem 479 for any `k ∈ K_remaining`.
- abc itself (the bridge starts *from* abc; it does not prove it).
- Base-2 eventual non-smoothness in any form — the primorial route is
  proved impossible, and no replacement argument is known here.
- `Σ_{p∈P_k} 1/p = ∞` in either track (Chebotarev-strength; finite
  log-log evidence only).
- The error clauses of `HDPrimeHalf` / `HDPrimeHalfTwo`.
- The master supply in either track; any nested-tower gcd supply.

## 6. Honest assessment

The conditional architecture from abc is now complete in Lean at base 4:
abc ⇒ ω≥1 eventually, and abc + Σ1/p-divergence ⇒ Main→∞. Two of the
three remaining inputs (abc, Chebotarev-strength divergence) are major
open problems in their own right, and the third (equidistribution) is the
project's original HD′ core. Phase 20 also permanently closes a tempting
dead end: base-2 non-smoothness will not come from abc + primorials.
This is a sharper map of the frontier, not a solution.

## 7. Recommendation

Next: (1) attack the error clause / equidistribution directly (the last
unreduced HD′ input); (2) search for a non-primorial base-2
non-smoothness argument (order/Zsigmondy hybrids); (3) commit Phases 10–20.
