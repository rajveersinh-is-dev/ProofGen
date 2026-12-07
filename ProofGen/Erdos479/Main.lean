module

public import ProofGen.Erdos479.Statement
public import ProofGen.Erdos479.PrimeAdjoining
public import ProofGen.Erdos479.LocalObstructions
public import ProofGen.Erdos479.SpecialCases
public import ProofGen.Erdos479.NegTwoPow
public import ProofGen.Erdos479.StructuralTheorems
public import ProofGen.Erdos479.BoundedSupport
public import ProofGen.Erdos479.MultiPrime
public import ProofGen.Erdos479.Recurrences
public import ProofGen.Erdos479.TwoPrimeStructure
public import ProofGen.Erdos479.MultiPrimeExtensions
public import ProofGen.Erdos479.StructuralBarriers
public import ProofGen.Erdos479.ClosingReductions
public import ProofGen.Erdos479.WeakenedReductions
public import ProofGen.Erdos479.CyclotomicObstructions
public import ProofGen.Erdos479.SubclassClassification
public import ProofGen.Erdos479.ReductionAudit
public import ProofGen.Erdos479.OrderLiftingAndShift
public import ProofGen.Erdos479.TransferAndMultiplicity
public import ProofGen.Erdos479.HigherOrderMonomialChains
public import ProofGen.Erdos479.Phase6LiftingDichotomy
public import ProofGen.Erdos479.Phase6PrimePowerGap
public import ProofGen.Erdos479.Phase6MonomialAndAlignment
public import ProofGen.Erdos479.BridgeLiftingTransfer
public import ProofGen.Erdos479.TrackFAnalyticDynamics
public import ProofGen.Erdos479.Phase7UnboundedLiftAndTrackE
public import ProofGen.Erdos479.Phase7PrimePowerGap
public import ProofGen.Erdos479.Phase7MonomialAndAlignment
public import ProofGen.Erdos479.Phase8TransferGraph
public import ProofGen.Erdos479.Phase8SeedAndObstructions
public import ProofGen.Erdos479.Phase9ReciprocalOrders
public import ProofGen.Erdos479.Phase9PrimePairConstruction
public import ProofGen.Erdos479.Phase9DirectSeed
public import ProofGen.Erdos479.Phase9TransferExtensions
public import ProofGen.Erdos479.Phase9Obstructions

/-!
# Erdős Problem 479 — Unified Verified Results

This module collects all machine-verified theorems for Erdős Problem 479:

1. `erdos_479_known_infinite`: `solutionSet k` is infinite for every
   `k ∈ {0, -1} ∪ {2^i : i ≥ 1} ∪ {-2^i : i ≥ 1}`.
2. `erdos_479_non_trivial`: Every `k ≠ 1` admits at least one solution `n > 1` in `A k`.
3. `erdos_479_finite_support_barrier`: For `k ∉ {-1, 0, 1}`, only finitely many `n ∈ A k`
   have all prime factors in any fixed finite set `S`.
4. `erdos_479_fixed_cofactor_barrier`: For `k` not a power of `2`, any fixed cofactor `M`
   yields only finitely many primes `p ∤ M` with `M * p ∈ A k`.
5. `adjoin_prime_of_dvd` (`PrimeAdjoining.lean`) & `adjoin_squarefree_finset_iff`
   (`MultiPrime.lean`): General single-prime and multi-prime adjoining theorems.
6. `A_le_one_infinite_iff`, `two_primes_gt_of_infinite_subset_A` (`BoundedSupport.lean`):
   Complete one-odd-prime classification (`k ∈ {0, -1} ∪ {2^(2^a)}`) and two-prime growth
   barrier for `k ∉ {0, -1} ∪ {2^i : i ≥ 1}`.
7. `ngai_lam_wong_step`, `alekseyev_map_mem_A` (`Recurrences.lean`):
   Coupled invariant step for `k = -2` and boundary-exact Alekseyev shift identity.
8. Phase 3 Track A (`TwoPrimeStructure.lean`): `A_two_pow_two_pow_omegaO_eq_two`
   (`A_{=2}(2^(2^s))` infinite for all `s`), `finite_fixed_cofactor_prime_ne_two_pow_exp`,
   `finite_mem_A_of_order_aligned_outside_support`, `finite_mem_A_of_equal_order_outside_support`,
   and `finite_two_pow_equal_order_odd_primes`.
9. Phase 3 Track B (`MultiPrimeExtensions.lean`): `odd_prime_pow_dvd_two_pow_mul_sub_iff`,
   `adjoin_composite_odd_iff`, `pow_modEq_self_mem_A_iff_orderOf`,
   `unbounded_orderOf_k_mod_oddPart_of_infinite`, and `H_adjoin_implies_infinite`.
10. Phase 3 Obstructions & Reductions (`StructuralBarriers.lean`, `ClosingReductions.lean`):
    `two_adic_descent_neg_two_pow_empty`, `gcd_orderOf_dvd_of_mem_A_two_pow`,
    `gcd_orderOf_dvd_of_mem_A_neg_two_pow`, `finite_mem_A_of_linear_order_dvd`,
    `finite_mem_A_of_bounded_order_exponent`, `adjoin_two_primes_iff`,
    `H_pair_implies_infinite`, and `erdos_479_reduced_to_remaining`.
11. Phase 4 Weakened Reductions (`WeakenedReductions.lean`):
    `two_pow_mul_odd_gt_one_not_mem_neg_two_pow`, `not_H_adjoin_neg_two_pow_pow`,
    `not_H_adjoin_zero`, `not_H_pair_zero`, `A_infinite_iff_exists_two_pow_oddPart_infinite`,
    `odd_k_solutionSet_infinite_iff`, `H_seeded_coprime_adjoin_implies_infinite`,
    `H_seeded_noncoprime_adjoin_implies_infinite`, `adjoin_odd_prime_pow_boost_iff`,
    `adjoin_two_pow_boost_iff`, `H_multi_pair_iff_solutionSet_infinite`,
    `H_anchor_pair_implies_infinite`, `not_T3_of_two_pow_gt_natAbs`, `H_analytic_iff_H_pair`,
    `H_analytic_anchored_implies_solutionSet_infinite`, and `erdos_479_reduced_to_weakened`.
12. Phase 4 Cyclotomic & Order Obstructions (`CyclotomicObstructions.lean`):
    `finite_mem_A_of_bounded_index_outside_support`, `exponential_factor_small_remainder_obstruction`,
    `mersenne_fermat_multiple_not_mem_A`, `finite_odd_of_bounded_fraction_order`,
    `orderOf_two_pow_sub_lower_bound`, `finite_mem_A_of_linear_order_dvd_iff`,
    `orderOf_two_dvd_oddPart_pow_imp_eq_one`, `oddPart_minFac_dvd_of_orderOf_two_dvd_mul_pow`,
    `finite_mem_A_of_orderOf_two_dvd_mul_oddPart`, `finite_mem_A_of_linear_order_dvd_v2_gcd`,
    `finite_mem_A_of_geometric_progression`, and
    `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le`.
13. Phase 4 Subclass Classification & Transfers (`SubclassClassification.lean`):
    `orderOf_k_eq_orderOf_two_div_gcd_of_mem_A`, `finite_mem_A_of_orderOf_k_le`,
    `finite_mem_A_of_orderOf_two_le`, `finite_mem_A_lt_two_large_order_primes`,
    `finite_mem_A_lt_two_large_order_two_primes`, `non_coprime_two_pow_mul_mem_A_iff`,
    `non_coprime_odd_prime_pow_mul_mem_A_iff`, `two_stage_crt_repair_compat_iff`,
    `mem_A_omegaO_eq_zero_iff`, `three_not_dvd_mem_A_of_mod_six_eq_one`,
    `six_not_dvd_mem_A_of_mod_six_eq_two`, `A_inter_omegaO_eq_one_empty_iff`,
    `A_inter_omegaO_eq_one_empty_remaining_iff`, `even_base_unified_power_transfer_mem_A`,
    `even_base_unified_power_transfer_infinite`, `even_base_two_pow_transfer_mem_A`,
    `even_base_two_pow_transfer_infinite`, `even_or_odd_power_transfer_mem_A`,
    `odd_prime_pow_transfer_mem_A`, `even_or_odd_power_transfer_infinite`,
    `even_ne_zero_exists_two_gt_one_mem_A`, and `mod_six_eq_five_exists_two_gt_one_mem_A`.
14. Phase 5 Bottleneck Audit, Order/Shift Obstructions & Multiplicity/Transfer
    (`ReductionAudit.lean`, `OrderLiftingAndShift.lean`, `TransferAndMultiplicity.lean`):
    `weakened_disjunction_iff_infinite`, `H_seeded_neg_two_pow`,
    `neg_two_pow_chain_two_val_tail`, `H_fs1_implies_H_seeded`,
    `erdos_479_reduced_to_H_alt_or_ExpFamAP`, `flt_divisor_finset_mem_A_iff`,
    `twisted_cyclotomic_mem_iff`, `orderOf_k_prime_pow_eq_of_mem_A`,
    `infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes`,
    `monomial_triangular_order_primeFactors`,
    `finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n`, `shift_order_dvd_u_pow_bound`,
    `finite_ngw_linear_shift_of_not_two_pow`, `alekseyev_no_nontrivial_power_cycle`,
    `bang_adjoin_index_bound`, `exact_power_transfer_zero_iff`,
    `exact_power_transfer_mem_A_iff`, `density_one_exists_two_gt_one_mem_A`,
    `crt_prime_pair_gap_family_mem_A`, `eighty_five_mem_A_two_add_five_pow`, and
    `two_hundred_seventeen_mem_A_two_add_seven_pow`.
15. Phase 6 Lifting Dichotomy Collapse, Prime-Power Gap & Alignment
    (`Phase6LiftingDichotomy.lean`, `Phase6PrimePowerGap.lean`,
     `Phase6MonomialAndAlignment.lean`):
    `orderOf_k_mod_oddPart_eq_outsideOrderIndex`, `finite_mem_A_of_outsideOrderIndex_le`,
    `infinite_A_iff_unbounded_outsideOrderIndex`, `orderOf_two_mod_prime_pow`,
    `wieferichOrderPrimes_487_mem_and_not_dvd_mem_A_ten`,
    `gap_iff_abs_two_sub_eq_prime_pow_ge_five`, `exists_three_gt_one_mem_A_of_omega_ge_three`,
    `exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two`,
    `odd_prime_pow_mem_A_iff`, `crt_prime_pair_gap_family_signed_mem_A`,
    `exact_neg_power_transfer_mem_A_iff`, `mod_six_eq_five_pow_three_pow_infinite`,
    `padicVal_two_pow_sub_k_dvd_of_mem_A`,
    `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le`,
    `mem_A_mul_prime_iff`, `infinite_of_goodBlockStep`, `bare_NAP_of_odd_mem_A`,
    `ExpFamAP_implies_NAPUnbounded`, `NAPUnbounded_implies_infinite`, and
    `RecurrenceAlign_implies_infinite`.
16. Research Track C Higher-Order Monomial Chains (`HigherOrderMonomialChains.lean`):
    `factorization_orderOf_two_prime_le_of_dvd_mul_pow`,
    `div_gcd_dvd_of_dvd_mul_pow`, `index_dvd_mul_n_of_dvd_mul_pow_two`,
    `orderOf_k_prime_eq_index`, `prime_dvd_k_pow_sub_one_of_index_dvd`,
    `prime_dvd_div_gcd_of_pow_two_dvd`,
    `prime_dvd_orderOf_k_prime_of_sq_dvd`,
    `finite_mem_A_of_forall_prime_index_dvd`,
    `finite_mem_A_of_sq_mul_pow_two_and_bounded_index`,
    `finite_mem_A_of_sq_mul_pow_two_of_bounded_excess`, and the concrete
    square chain `fifty_seven_mem_A_sixty_five` (`57 ∈ A 65`,
    `3 ∣ ord_19(65)`).
17. Bridge Theorems: Lifting Dichotomy × Power Transfer
    (`BridgeLiftingTransfer.lean`):
    `factorization_le_of_pow_dvd_mem_A` (exponent cap
    `e ≤ v_q(k^{ord_q(k)} - 1)`), `mem_wieferichOrderPrimes_of_pow_two_dvd_of_mem_A`,
    distinguished-prime exclusions for `k = ±ℓ^a`
    (`not_prime_dvd_mem_A_of_prime_pow_abs`,
    `prime_pow_abs_not_mem_oddPrimeSupport`,
    `prime_pow_abs_not_mem_wieferichOrderPrimes`,
    `mul_prime_pow_abs_not_mem_A`), gap-prime criteria for `k = 2 ± ℓ^a`
    (`prime_sq_mem_A_iff_wieferich_two_add_prime_pow`,
    `prime_sq_mem_A_iff_wieferich_two_sub_prime_pow`), power-transfer
    monotonicity of `W^*` (`wieferichOrderPrimes_subset_pow`,
    `mem_wieferichOrderPrimes_pow_iff_of_not_dvd`,
    `wieferichOrderPrimes_pow_infinite_iff`,
    `unbounded_outsideOrderIndex_pow_of_finite_wieferich`,
    `unbounded_outsideOrderIndex_pow_of_aligned_infinite`,
    `not_mul_mem_pow_of_odd_of_two_dvd`), the gap-prime transfer iff
    `mem_A_pow_prime_iff_orderOf_two_dvd`, and boost finiteness
    (`mul_prime_pow_mul_prime_pow_mem_A_iff`,
    `mul_prime_pow_not_mem_A_of_gt_bound`, `not_pure_prime_pow_chain`,
    `exists_chain_not_pure_prime_pow_of_H_seeded`,
    `orderOf_prime_dvd_of_prime_pow_boost`).
18. Phase 9 Operation Reciprocal Prime Construction (`Phase9ReciprocalOrders.lean`,
    `Phase9PrimePairConstruction.lean`, `Phase9DirectSeed.lean`,
    `Phase9TransferExtensions.lean`, `Phase9Obstructions.lean`):
    exact discrete-logarithm/subgroup `iff` (`four_pow_sub_dvd_iff_discreteLog`),
    symmetrical order/Legendre identities, unconditional Dirichlet infinitude
    of admissible primes `P_k` (`admissibleFourPrimes_infinite_iff`), four-prime
    reciprocal supply equivalence, gap/even witnesses (`k=9, 27, -29, 6, 10, 12`),
    `k = -6` `T_k`-orbit refutation (`k_neg_six_tk_1030_not_mem`), pre-seed
    cofactor pinning (`preseed_cofactor_residue_pinning`), transfer-graph
    rigidity/closure (`alekseyev_add_sign_flip_mem_A`, `odd_order_power_transfer_mul_closed`,
    `twenty_one_no_nontrivial_universal_transfer`), `k = -(2^(2^a))` impossibility,
    pure-congruence obstruction, and Mersenne/Fermat map finiteness.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Unified infinitude theorem for all resolved families:
`k = 0`, `k = -1`, `k = 2^i` (`i ≥ 1`), and `k = -2^i` (`i ≥ 1`). -/
theorem erdos_479_known_infinite {k : ℤ}
    (hk : k = 0 ∨ k = -1 ∨ (∃ i : ℕ, 1 ≤ i ∧ k = (2 : ℤ) ^ i) ∨
      (∃ i : ℕ, 1 ≤ i ∧ k = -((2 : ℤ) ^ i))) :
    (solutionSet k).Infinite := by
  rcases hk with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact erdos_479_zero
  · exact erdos_479_neg_one
  · exact erdos_479_two_pow hi
  · exact erdos_479_neg_two_pow hi

/-- Every integer `k ≠ 1` admits a nontrivial solution `n > 1` in `A k`. -/
theorem erdos_479_non_trivial {k : ℤ} (hk : k ≠ 1) :
    ∃ n : ℕ, 1 < n ∧ n ∈ A k :=
  exists_gt_one_mem_A hk

/-- Every `k ∉ {-1, 0, 1}` has only finitely many solutions in `A k` supported on any
fixed finite set of primes `S`. -/
theorem erdos_479_finite_support_barrier {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (S : Finset ℕ) :
    { n : ℕ | n ∈ A k ∧ n.primeFactors ⊆ S }.Finite :=
  finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 S

/-- Every `k` not of the form `2^i` admits only finitely many solutions `M * p ∈ A k`
with fixed cofactor `M ≥ 1` and prime `p ∤ M`. -/
theorem erdos_479_fixed_cofactor_barrier {k : ℤ}
    (hk : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) {M : ℕ} (hM : 0 < M) :
    { p : ℕ | p.Prime ∧ ¬ p ∣ M ∧ M * p ∈ A k }.Finite :=
  finite_fixed_cofactor_prime_of_not_two_pow hk hM

/-- Complete Phase 2 Track A1 classification: `A(k)` contains infinitely many elements
with at most one odd prime factor iff `k ∈ {0, -1} ∪ {2^(2^a) : a ≥ 0}`. -/
theorem erdos_479_bounded_one_odd_prime_iff (k : ℤ) :
    (A k ∩ { n : ℕ | omegaO n ≤ 1 }).Infinite ↔
      k = 0 ∨ k = -1 ∨ ∃ a : ℕ, k = (2 : ℤ) ^ (2 ^ a) :=
  A_le_one_infinite_iff k

/-- Every `k ∉ {0, -1} ∪ {2^i : i ≥ 1}` has unbounded second-largest prime factor on every
infinite subset of `A k`. -/
theorem erdos_479_two_prime_growth_barrier {k : ℤ}
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, 1 ≤ i → k ≠ (2 : ℤ) ^ i)
    {T : Set ℕ} (hTA : T ⊆ A k) (hTinf : T.Infinite) (B : ℕ) :
    ∃ n ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ B < p ∧ B < q ∧ p ∣ n ∧ q ∣ n :=
  two_primes_gt_of_infinite_subset_A hk0 hkm1 hk2pow hTA hTinf B

end ProofGen.Erdos479
