# Phase 9 Unresolved Mathematical Obligations

## 1. Primary Unresolved Obligation

For **every** fixed unresolved parameter `k₀ ∈ K_{remaining} = ℤ \ ({0, -1, 1} ∪ {±2^i : i ≥ 1})`, it remains **open**:
1. **Existence of an unconditional seed:** Construct a single fixed `k₀ ∈ K_{remaining}` and prove `(A k₀).Infinite`.
2. **Unconditional reciprocal-pair supply (`ReciprocalTwoHypothesis k₀`):** Prove `∀ B : ℕ, ReciprocalTwoPair k₀ B` (equivalently `ReciprocalFourPrimeSupply k₀` for `k₀ ∉ {4^i}`) for a single even `k₀ ∈ K_{remaining}` (such as `k₀ ∈ {6, -6, 10, 12, 14, 18}`).

---

## 2. Exact Structural Gap Behind the Obstruction

Phase 9 proved that:
- `admissibleFourPrimes k₀` is unconditionally infinite for every `k₀ ∉ {-1, 0, 1}` (`admissibleFourPrimes_infinite_iff`),
- `p ∣ 4^q - k₀` alone is solvable unconditionally for infinitely many primes `q` once `p ∈ admissibleFourPrimes k₀`,
- **BUT** closing `q ∣ 4^p - k₀` simultaneously requires forcing a prime factor `q ∣ 4^p - k₀` to occupy the **single** discrete-logarithm congruence class `q ≡ e_p (mod ord_p(4))` (`four_pow_sub_dvd_iff_discreteLog`), where `2^{ord_p(4)} + 1 ≥ p` (`prime_le_two_pow_orderOf_four_add_one`).

Furthermore:
- Pure congruence conditions on `(4^p - k₀) (mod d)` cannot isolate residue class `e_p` when `φ(d) ≥ 3` (`pure_congruence_obstruction_zmod_units`),
- Cyclotomic/reducible polynomial splittings (`k = 324 = 4·3^4`, `poly_four_mul_pow_four_factorizations`) solve one side deterministically (`p = 2^5 - 3 = 29 ∣ 4^{11} - 324`) without forcing `q ∣ 4^p - k` (`quartic_reducible_324_counterexample`),
- Standard exponential families (`m * (2^e ± 1)`, `t * (2^t ± 1)`) and finite-seed power/Alekseyev transfers out of `{0, -1, ±2^i}` are unconditionally proved finite (`Phase9Obstructions.lean`, `Phase9TransferExtensions.lean`).

---

## 3. Recommended Phase 10 Direction

Any genuine breakthrough into `K_{remaining}` must break **either**:
1. **Analytic / sieve control over prime divisors of `4^p - k₀` (or `2^p - k₀`):** prove infinitely many primes `p` admit a prime divisor `q ∣ 4^p - k₀` satisfying a simultaneous congruence/Artin condition (`q ≡ log_4(k₀) (mod ord_p(4))` and `p ≡ log_4(k₀) (mod ord_q(4))`), OR
2. **Non-cyclotomic dynamical / multi-prime recurrence invariant** (avoiding both `k = -6`'s `T_k` obstruction and `m * (2^e ± 1)` finiteness) that preserves `n ∈ A(k₀)` along an unbounded sequence of distinct prime-factor sets.
