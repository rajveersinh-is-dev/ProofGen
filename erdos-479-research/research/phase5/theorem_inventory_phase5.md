# Erdős Problem 479 — Phase 5 Complete Theorem Inventory (40 New Audited Declarations; 159 Total)

All 40 new Phase 5 declarations compile cleanly under `lake build` (`6546` jobs, exit `0`, zero `sorry`) and pass `lake env lean erdos-479-research/formal/AxiomAudit.lean` (`159` total audited declarations, depending strictly on `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`).

Status legend:
- **FORMALIZED & AUDITED**: machine-checked in Lean 4 on standard axioms only.
- **FORMALIZED REDUCTION AUDIT**: clarifies logical structure/non-circularity/obstructions of conditional reductions.

---

## Module 18: `ProofGen/Erdos479/ReductionAudit.lean` (13 declarations audited)

| # | Lean Symbol | Category | Mathematical Claim |
|---|---|---|---|
| 1 | `weakened_disjunction_iff_infinite` | Audit `[FORMALIZED & AUDITED]` | For `k ≠ 1`, `H_seeded_noncoprime_adjoin k ∨ H_multi_pair k ∨ H_analytic_anchored k ↔ (solutionSet k).Infinite` (`H_multi_pair` makes the Phase 4 disjunction propositionally equivalent to the conclusion). |
| 2 | `H_seeded_noncoprime_adjoin_iff_chain` | Group A `[FORMALIZED & AUDITED]` | Equivalent infinite non-coprime chain reformulation `n₀ ∈ A k → n₁ → n₂ → ...` (`n_{r+1} = n_r * Q_r`, `Q_r > 1`). |
| 3 | `H_seeded_neg_two_pow` | Group A `[FORMALIZED & AUDITED]` | For ALL `i ≥ 1` (including `i = 2^a`), `H_seeded_noncoprime_adjoin (-(2^i : ℤ))` holds via seed `2^i` (`2 * i ≤ n` invariant avoids the `2^a`-level obstruction). |
| 4 | `neg_two_pow_chain_two_val_tail` | Group A `[FORMALIZED & AUDITED]` | Sharp 2-adic tail invariant for `k = -(2^(2^a))`: `2^b * m ∈ A k` (`Odd m, m > 1`) implies `b ≠ a`, `2^(b+1) ∣ m - 1` when `b < a`, and `2^(a+1) ∣ m - 1` when `a < b`. |
| 5 | `H_fs1_implies_H_seeded` | Group A `[FORMALIZED & AUDITED]` | König finite-branching transfer: finite set of rank-1 step seeds `H_fs1 k` implies single-seed `H_seeded_noncoprime_adjoin k` for `k ∉ {0, 1, -1} ∪ {2^i}`. |
| 6 | `H_fs2_implies_infinite` | Group A `[FORMALIZED & AUDITED]` | Bounded-rank finite-seed-set criterion `H_fs2 k` implies `(solutionSet k).Infinite`. |
| 7 | `H_alt_implies_infinite` | Group A `[FORMALIZED & AUDITED]` | `H_alt k := H_seeded_noncoprime_adjoin k ∨ H_fs2 k` implies `(solutionSet k).Infinite`. |
| 8 | `ExpFamAP_implies_infinite` | Group B `[FORMALIZED & AUDITED]` | Exponent-first CRT-AP framework `ExpFamAP k` implies `(solutionSet k).Infinite`. |
| 9 | `erdos_479_reduced_to_H_alt_or_ExpFamAP` | Phase 5 Reduction `[FORMALIZED & AUDITED]` | Non-tautological weakened reduction: for `k ∉ {0, -1, 1} ∪ {±2^i : i ≥ 1}`, `(H_alt k ∨ H_analytic_anchored k ∨ ExpFamAP k) → (solutionSet k).Infinite`. |
| 10 | `flt_divisor_finset_mem_A_iff` | Group C `[FORMALIZED & AUDITED]` | Exact finite-set FLT divisor criterion: for odd primes `p ∣ n ∈ A k` and primes `q ∈ P`, `n * ∏ q^e ∈ A k ↔ ...` (`2^(q*t) = k mod q` & `ord_q(2) ∣ ...`). |
| 11 | `flt_divisor_pair_mem_A_iff` | Group C `[FORMALIZED & AUDITED]` | Two-prime FLT divisor pair `p * q ∈ A k` iff `q ∣ 2^p - k` and `p ∣ 2^q - k` (when `p ≠ q`). |
| 12 | `twisted_cyclotomic_mem_iff` | Group C `[FORMALIZED & AUDITED]` | Corrected twisted cyclotomic criterion (`2^n = ζ * k` mod `p`, `ζ^D = 1`, `Q ≡ 1 [MOD D]`): `(p : ℤ) ∣ 2^(n*Q) - k ↔ (k : ZMod p)^(Q - 1) = ζ⁻¹` (fixing false bare `Q ≡ 1 [MOD D]` claim). |
| 13 | `twisted_cyclotomic_prime_not_dvd` | Group C `[FORMALIZED & AUDITED]` | Auxiliary non-divisibility for twisted cyclotomic residue `ζ * k`. |

## Module 19: `ProofGen/Erdos479/OrderLiftingAndShift.lean` (15 declarations audited)

| # | Lean Symbol | Category | Mathematical Claim |
|---|---|---|---|
| 14 | `orderOf_k_prime_pow_eq_of_mem_A` | Group D (N2) `[FORMALIZED & AUDITED]` | Exact odd-exponent cap: for odd prime `p`, `e ≥ 1`, `p^e ∣ n ∈ A k`, `orderOf (k : ZMod (p^e)) = orderOf (k : ZMod p)`. |
| 15 | `odd_prime_pow_dvd_k_pow_orderOf_sub_one` | Group D (N2) `[FORMALIZED & AUDITED]` | Sharpening of `p^(e)` bound: `((p^e : ℕ) : ℤ) ∣ k ^ orderOf (k : ZMod p) - 1`. |
| 16 | `oddPrimeOrderLcm_pos` | Group D (N3) `[FORMALIZED & AUDITED]` | Positivity `0 < oddPrimeOrderLcm n` (`Λ(n) > 0`). |
| 17 | `oddPrimeOrderLcm_dvd_orderOf` | Group D (N3) `[FORMALIZED & AUDITED]` | `oddPrimeOrderLcm n ∣ orderOf (2 : ZMod (oddPart n))`. |
| 18 | `orderOf_k_dvd_outsideOrderIndex_mul_liftingExcess` | Group D (N3) `[FORMALIZED & AUDITED]` | Structural factorization `orderOf (k : ZMod (oddPart n)) ∣ X(n) * U(n)`. |
| 19 | `prime_dvd_liftingExcess_imp_mem_wieferichOrderPrimes` | Group D (N3) `[FORMALIZED & AUDITED]` | Every prime `p ∣ U(n)` (`n ∈ A k`) satisfies `p^2 ∣ n` and `p ∈ wieferichOrderPrimes k` (`W_k^*`). |
| 20 | `infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes` | Group D (N3) `[FORMALIZED & AUDITED]` | **Prime-Order vs. Prime-Power Lifting Dichotomy:** for `k ∉ {-1, 0, 1}`, if `(A k).Infinite` then EITHER `X(n)` is unbounded on `A k` OR infinitely many `p ∈ W_k^*` have `∃ n ∈ A k, p^2 ∣ n`. |
| 21 | `mem_A_prime_dvd_sub_one_of_orderOf_dvd` | Group D (N4) `[FORMALIZED & AUDITED]` | `p ∣ n ∈ A k` (`p` odd) and `orderOf (2 : ZMod p) ∣ n → (p : ℤ) ∣ k - 1`. |
| 22 | `monomial_triangular_order_primeFactors` | Group D (N4) `[FORMALIZED & AUDITED]` | Triangularity under `orderOf (2 : ZMod (oddPart n)) ∣ C * n^d`: any prime `q ∣ orderOf (2 : ZMod p)` satisfies `q ∣ C ∨ (q = 2 ∧ 2 ∣ n) ∨ (q ∈ (oddPart n).primeFactors ∧ q < p)`. |
| 23 | `finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n` | Group D (N4) `[FORMALIZED & AUDITED]` | Removes `ω_o ≤ R` for `d = 1`: `{n ∈ A k | ∀ p ∈ (oddPart n).primeFactors, orderOf (2 : ZMod p) ∣ C * n}` is FINITE for `k ∉ {-1, 0, 1}`, `C ≥ 1`. |
| 24 | `shift_step_mem_A_iff` | Group E `[FORMALIZED & AUDITED]` | For odd `M > 0`, `s ≤ n`: `(M : ℤ) ∣ 2^n - 2^s * u ↔ (2 : ZMod M)^(n - s) = (u : ZMod M)`. |
| 25 | `shift_order_dvd_u_pow_bound` | Group E `[FORMALIZED & AUDITED]` | Sharp NGW threshold: `(M : ℤ) ∣ u^(D / gcd D (n - s)) - 1` (`D = orderOf (2 : ZMod M)`). |
| 26 | `finite_ngw_linear_shift_of_not_two_pow` | Group E `[FORMALIZED & AUDITED]` | Unconditional finiteness of `orderOf (2 : ZMod (oddPart n)) ∣ L * (n - s)` for `k = 2^s * u` (`|u| > 1`). |
| 27 | `alekseyev_no_nontrivial_power_cycle` | Group E `[FORMALIZED & AUDITED]` | `2 ≤ n` and `n + |k| < 2^n` imply `n < (ngwShift k)^[t] n` for all `t ≥ 1` (no cycle above threshold). |
| 28 | `bang_adjoin_index_bound` | Group E `[FORMALIZED & AUDITED]` | Bang-index order bound: `d < p ≤ (k^(d / gcd d n) - 1).natAbs` for `k ∉ {-1, 1}`, `p ∣ oddPart n`. |

## Module 20: `ProofGen/Erdos479/TransferAndMultiplicity.lean` (12 declarations audited)

| # | Lean Symbol | Category | Mathematical Claim |
|---|---|---|---|
| 29 | `modEq_pow_prime_pow_from_ge` | Group F `[FORMALIZED & AUDITED]` | Generalized LTE congruence lift: `a ≡ y [ZMOD p^b]` (`b ≥ 1`) implies `a^(p^e) ≡ y^(p^e) [ZMOD p^(b+e)]`. |
| 30 | `exact_power_transfer_zero_iff` | Group F `[FORMALIZED & AUDITED]` | Zero-base power transfer: for `t ∈ A 0`, `m ≥ 1`, `m * t ∈ A (0^m) ↔ ∃ r, m = 2^r`. |
| 31 | `exact_power_transfer_mem_A_iff` | Group F `[FORMALIZED & AUDITED]` | Exact Power-Transfer IFF (`c ≠ 0, t ∈ A c, m ≥ 1`): `m * t ∈ A (c^m) ↔ (2 ∣ m → Even c) ∧ ∀ p.Prime odd ∣ m, ¬ p ∣ c ∧ orderOf ((2 : ZMod p)^t * c⁻¹) ∣ m`. |
| 32 | `power_transfer_infinite_of_infinite_A` | Group F `[FORMALIZED & AUDITED]` | Transfers infinitude from filtered infinite `S ⊆ A c` to `A (c^m)`. |
| 33 | `power_transfer_multiplicity_of_pairs` | Group F `[FORMALIZED & AUDITED]` | Transfers distinct pair `{t₁, t₂} ⊆ A c` to `{m*t₁, m*t₂} ⊆ A (c^m)`. |
| 34 | `primeFactors_two_sub_subset_A_gt_one` | Group F `[FORMALIZED & AUDITED]` | Every prime `p ∈ (2 - k).natAbs.primeFactors` satisfies `1 < p ∧ p ∈ A k`. |
| 35 | `exists_two_gt_one_mem_A_of_not_isPrimePow` | Group F `[FORMALIZED & AUDITED]` | For `k ∉ {1, 2, 3}` with `¬ IsPrimePow |2 - k|`, `∃ n₁ ≠ n₂ > 1` in `A k`. |
| 36 | `density_one_exists_two_gt_one_mem_A` | Group F `[FORMALIZED & AUDITED]` | **Density-1 Multiplicity Theorem:** outside `{1, 3}` and density-0 gap `k % 6 ∈ {1, 3} ∧ IsPrimePow |2 - k|`, `A k` has ≥ 2 distinct elements `> 1`. |
| 37 | `two_prime_add_prime_pow_mem_A` | Group F `[FORMALIZED & AUDITED]` | Exact IFF for `p * q ∈ A (2 + p^r)` (`p ≠ q` primes, `r ≥ 1`). |
| 38 | `crt_prime_pair_gap_family_mem_A` | Group F `[FORMALIZED & AUDITED]` | General `(p, q)` CRT AP family `{p, p*q} ⊆ A (2 + p^(e₀ + (q-1)t))` inside `|2 - k| = p^e`. |
| 39 | `eighty_five_mem_A_two_add_five_pow` | Group F `[FORMALIZED & AUDITED]` | Infinite prime-power-gap family (`k ≡ 3 mod 6`, `|2-k| = 5^m`): `5, 85 ∈ A (2 + 5^m)` for `m % 16 = 4`. |
| 40 | `two_hundred_seventeen_mem_A_two_add_seven_pow` | Group F `[FORMALIZED & AUDITED]` | Infinite prime-power-gap family (`k ≡ 3 mod 6`, `|2-k| = 7^m`): `7, 217 ∈ A (2 + 7^m)` for `m % 15 = 3`. |
