# Phase 14 — Operation Coherent Pool: Final Report

**Outcome: FAILED to achieve G1–G4.** No fixed `k ∈ K_remaining` was proved infinite, no new
infinite class was reached, no named-conjecture equivalence was proved, and no disproof was
found. The phase delivered four kernel-checked criteria/obstructions and decisive negative
computational evidence. This report does not relabel the failure.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** on
`K_remaining = ℤ \ ({0, −1, 1} ∪ {±2^i : i ≥ 1})`. `Statement.lean` is byte-identical.

## 2. Kernel-checked results (`Phase14CoherentPool.lean`, 4 theorems)

1. `coherent_pool_mem_A`: a pool of odd primes with `p − 1 ∣ L`, `2^E ≡ k (mod p)` and
   `∏S ≡ E (mod L)` gives `∏S ∈ A k`.
2. `finite_pool_of_ne_two_pow`: `k ≠ 2^E` ⟹ `{p : p prime, p ∣ 2^E − k}` is finite.
3. `dvd_c_mul_c_sub_one_of_mem_sq`: `pq ∈ A(c²)` and `2^p ≡ c (mod q)` ⟹ `q ∣ c(c−1)`.
4. `dvd_c_mul_c_add_one_of_mem_sq`: `pq ∈ A(c²)`, `q ≠ 2`, `2^p ≡ −c (mod q)` ⟹
   `q ∣ c(c+1)`.

## 3. Programme results

- **Coherent pool.** Exhaustive search for `E ≤ 120` over `k = −3, 18, 36, 5`: maximum set
  size `3`, maximum `n = 86555`, no size growth and only a handful of distinct `n`. The
  largest record coincides with the Phase 10 pre-seed chain `35 → 86555`, so the mechanism
  appears to be the pre-seed adjoining mechanism in subgroup form (not proved in general).
  Classified [COMPUTED] and demoted.
- **Signed pairs.** Closed as a route to unbounded `A(c²)` members by theorems 3–4: the
  compatible primes are confined to the divisors of a fixed integer `c(c∓1)`.
- **`HD′`.** `D(X)` increments (`0.15–0.30`) are comparable to the `log log X` increment
  (`0.16`) between `10^4` and `5·10^4`, giving heuristic support for the divergence input
  only. The equidistribution half remains entirely open.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8262 jobs)`, 0 errors,
  0 `sorry` warnings.
- Axiom audit: **exit 0**, **410** declarations, **0** non-standard axioms.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase14_verify_suite.py`: **exit 0**, `PASS`.

## 5. WHAT IS NOT PROVED

- Erdős Problem 479 for any `k ∈ K_remaining`.
- The master supply, `ReciprocalTwoHypothesis`, `ReciprocalFourPrimeSupply`,
  `ReciprocalCompositeSupply`, `SelfLogSupply`, `SelfLogSupplyOdd`, `NetworkSupply`.
- Existence of coherent sets of size ≥ 4, or their nonexistence.
- `HD′`, `∑ 1/φ(d_p) = ∞`, `∑ 1/p = ∞`, `ω(4^p − k) → ∞`.
- Any new transfer for odd squares.

## 6. Honest assessment

Phase 14 closed two more mechanism families (coherent pools and signed pairs) and sharpened
the analytic route's empirical case, but it did not move the frontier: the master supply is
still the single obstacle. The most defensible next move is the analytic `HD′` track or a
genuinely new idea; repeating pool/chain/spectrum searches will not help.

## 7. Recommendation

Pivot to `HD′`: formalize the character-orthogonality bridge, state the exact averaged
estimate, and pursue it conditionally. In parallel, keep the verified artifact green and
commit Phases 10–14 so the work is not lost.
