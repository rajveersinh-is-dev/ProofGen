# Phase 3 — Two-Prime Families, Order-Aligned Barriers & Exact Multi-Prime Reductions

**Git Baseline Commit:** `573e2f6` (`Phase 3: Operation Erdos Closure (two-prime families, multi-prime iff, barriers, reductions, 59 audited theorems)`)
**Modules:** `TwoPrimeStructure.lean`, `MultiPrimeExtensions.lean`, `StructuralBarriers.lean`, `ClosingReductions.lean`

---

## 1. Executive Summary

Phase 3 ("Operation Erdős Closure") completed the `ω_o(n) = 2` family for all Fermat powers `k = 2^(2^s)`, generalized multi-prime adjoining from squarefree sets to arbitrary odd composites `Q = ∏ p^{e_p}` (with exact `orderOf (k : ZMod (oddPart n)) ∣ Q - 1` criteria), established four sharp cyclotomic/order obstructions (two-adic descent on `k = -2^(2^a)`, `gcd` order bounds on `±2^i`, linear period barriers, and fixed-`L` Carmichael prime-pool finiteness), and packaged the exact conditional reduction `erdos_479_reduced_to_remaining`.

---

## 2. Formalized Modules & Verified Results

### 2.1 [`TwoPrimeStructure.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/TwoPrimeStructure.lean) (10 declarations)
- Defines `outsideOddCofactor S n` and `insideCofactor S n` (`insideCofactor_mul_outsideOddCofactor`, `insideCofactor_le_max`).
- `A_two_pow_two_pow_omegaO_eq_two`: proves `(A (2^(2^s)) ∩ {n | omegaO n = 2}).Infinite` for every `s : ℕ` via `n = 2^s * p * q` with Aurifeuillean primes.
- `finite_fixed_cofactor_prime_ne_two_pow_exp`: refines Phase 1's fixed-cofactor barrier to `k = 2^i` whenever `M ≠ i`.
- `finite_mem_A_of_order_aligned_outside_support` (via `peel_aligned_prime_dvd_two_pow_sub`): for `k ∉ {0, -1} ∪ {2^i}`, any `n = M * Q ∈ A k` whose outside odd primes satisfy `orderOf (2 : ZMod p) ∣ Q - 1` lies in a finite set.
- `finite_mem_A_of_equal_order_outside_support` & `finite_two_pow_equal_order_odd_primes`: rules out common-order odd prime pools when `k ∉ {0, -1} ∪ {2^i}` (and even for `k = 2^i` when `i ≠ 2^s`).

### 2.2 [`MultiPrimeExtensions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/MultiPrimeExtensions.lean) (12 declarations)
- `odd_prime_pow_dvd_two_pow_mul_sub_iff`: exact prime-power lifting equivalence (`(p^e : ℤ) ∣ 2^(M * p^e) - k ↔ (p : ℤ) ∣ 2^M - k ∧ (p^e : ℤ) ∣ k^(p - 1) - 1`).
- `adjoin_composite_odd_iff`: full extension to arbitrary odd composite `Q = ∏ p^{e_p}` coprime to `n`.
- `pow_modEq_self_mem_A_iff_orderOf`: reduces `k^Q ≡ k [ZMOD n]` for `n ∈ A k` cleanly to `orderOf (k : ZMod (oddPart n)) ∣ Q - 1`.
- `unbounded_orderOf_k_mod_oddPart_of_infinite`: for `k ∉ {-1, 0, 1}`, `orderOf (k : ZMod (oddPart n))` is unbounded along any infinite subset of `A k`.
- `H_adjoin_implies_infinite`: proves `(solutionSet k).Infinite` from multi-prime adjoining hypothesis `H_adjoin`.

### 2.3 [`StructuralBarriers.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/StructuralBarriers.lean) (6 declarations)
- `two_adic_descent_neg_two_pow_empty`: rules out `n = 2^a * p^b * q^c ∈ A (-(2^(2^a)))` with distinct odd primes `p, q` and `b, c ≥ 1`.
- `gcd_orderOf_dvd_of_mem_A_two_pow` & `gcd_orderOf_dvd_of_mem_A_neg_two_pow`: sharp `gcd(ord_p(2), ord_q(2))` divisibility bounds on two-prime solutions for `±2^i`.
- `finite_mem_A_of_linear_order_dvd`: for `k ∉ {0} ∪ {±2^i}`, `{n ∈ A k | orderOf (2 : ZMod (oddPart n)) ∣ A * n + B}.Finite`.
- `finite_mem_A_of_bounded_order_exponent`: for `k ∉ {0, -1} ∪ {2^i}` and fixed `L ≥ 1`, rules out infinite sets supported entirely on `{ p : orderOf (2 : ZMod p) ∣ L }`.

### 2.4 [`ClosingReductions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/ClosingReductions.lean) (3 declarations)
- `adjoin_two_primes_iff`: exact two-prime simultaneous adjoining equivalence using `orderOf (k : ZMod (oddPart n)) ∣ p₁ * p₂ - 1`.
- `H_pair_implies_infinite`: gap-free reduction from coupled two-prime pairs `2^a * p * q ∈ A k` (`p, q > B`) to `(solutionSet k).Infinite`.
- `erdos_479_reduced_to_remaining`: reduces `Erdos479Statement` to proving `H_adjoin k ∨ H_pair k` on `K_{remaining}`.
