Adversarial audit underway — checking ReductionAudit, OrderLiftingAndShift, and TransferAndMultiplicity against their stated claims, with no weakening or hidden assumptions.
Definitions of `A`, `H_seeded_*`, and `H_multi_pair` check out so far. Now probing the boundary cases for `H_seeded_neg_two_pow` and the 2-adic tail.
No unconditional `Erdos479Statement` proof found in the modules. Now running the full build and axiom audit before issuing verdicts.
Build passes and all 36 audited theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. One last check: confirming no equivalence theorem makes `H_alt`/`ExpFamAP` secretly tautological.
## Overall verdict

All symbols below are in `ProofGen.Erdos479`. I found **no critical mathematical or Lean formalization error** in the three modules. The main caveats are scope/documentation issues, not false statements. In particular, `Erdos479Statement` remains open: it is only derived conditionally.

Verification performed:

- `lake build` completed successfully: `Build completed successfully (6546 jobs)`, with no `declaration uses 'sorry'` warnings; remaining warnings in these files are linter/style warnings.
- `#print axioms` for the major theorems named below returned only `[propext, Classical.choice, Quot.sound]`.

## `ReductionAudit.lean`

- `weakened_disjunction_iff_infinite`: **faithful**. For `k ≠ 1`, the old disjunction is indeed equivalent to infinitude because `H_multi_pair_iff_solutionSet_infinite` gives `H_multi_pair k ↔ (solutionSet k).Infinite`.
- `H_seeded_noncoprime_adjoin_iff_chain`: **faithful**. The seeded set definition corresponds exactly to an infinite strictly increasing divisibility chain inside `A k`; positivity makes the quotient `> 1`.
- `H_seeded_neg_two_pow`: **faithful for all `i ≥ 1`**, including `i = 2^a`. The seed `2^i` and the exclusion `n ≠ i + 3` are legitimate: `exists_prime_dvd_two_pow_add_one` needs `n - i ≠ 3`. This avoids the universal-adjoin obstruction by restricting to a seeded “good” set.
- `neg_two_pow_chain_two_val_tail`: **faithful**, given `Odd m`, `1 < m`, and `2^b * m ∈ A (-(2^(2^a)))`. The hypotheses correctly force `b ≠ a` and the stated one-sided `2`-adic divisibilities. The name says “tail,” but the formal statement is about any such element; read the statement, not the name.
- `H_fs1_implies_H_seeded`: **faithful**. The key point is `adjoinStepLe_one_finite`: for `k ∉ {-1,0,1}` and `k ≠ 2^t` for all `t`, one-new-odd-prime successors are finitely branching, so the König-style argument is not assuming its conclusion.
- `H_fs2_implies_infinite`, `H_alt_implies_infinite`: **faithful**. `reachLe_mem_A` correctly propagates membership in `A k` along `ReachLe`.
- `ExpFamAP_implies_infinite`: **faithful**. `ExpFamAP` requires `0 < D`, arbitrarily large odd `Q` with `2^t < Q`, divisibility at exponent `s₀ + D*t`, and alignment `Q ≡ s₀ + D*t [MOD orderOf (2 : ZMod (p^e))]` for every odd prime-power divisor. That alignment is exactly what upgrades the divisibility to `Q ∈ A k`.
- `flt_divisor_finset_mem_A_iff` and `flt_divisor_pair_mem_A_iff`: **faithful exact criteria** under the stated hypotheses: primes in `P` are odd, do not divide `n`, and each divides `2^n - k`. Empty `P` is handled correctly (`Q = 1`). The formulae use `orderOf (k : ZMod _)` rather than a discrete logarithm, as claimed.
- `twisted_cyclotomic_mem_iff`: **faithful** under `p` prime ≠ `2`, `¬ (p:ℤ) ∣ k`, `1 ≤ Q`, `(2 : ZMod p)^n = ζ * k`, `ζ^D = 1`, and `Q ≡ 1 [MOD D]`. The edge case `D = 0` collapses to `Q = 1` and still works; `ζ ≠ 0` is correctly derived.
- `twisted_cyclotomic_prime_not_dvd`: **faithful**; `ζ ≠ 1` is essential and correctly used with Fermat little theorem in `ZMod p`.

### Tautology audit for `erdos_479_reduced_to_H_alt_or_ExpFamAP`

This genuinely avoids the `H_multi_pair` tautology **syntactically and structurally**: the remaining hypothesis no longer mentions `H_multi_pair`, and no equivalence `H_alt k ↔ Infinite` or `ExpFamAP k ↔ Infinite` is proved. `H_multi_pair` was tautological as a closing hypothesis because it was proved equivalent to infinitude. By contrast, `H_alt` demands a seeded chain or finite-seed `≤2`-new-odd-prime reachability, and `ExpFamAP` demands a fixed arithmetic-progression exponent family with prime-power alignment conditions.

Two cautions:

1. The theorem is still **conditional**: it assumes, for generic `k`,  
   `H_alt k ∨ H_analytic_anchored k ∨ ExpFamAP k`.  
   The name omits the middle `H_analytic_anchored` disjunct.
2. “Non-tautological” here means “not definitionally/provably equivalent to infinitude in the development,” not a proved strictness/separation theorem. No countermodel proving strict weakness is supplied.

The case dispatch is correct: `k = 0`, `k = -1`, `k = 2^i` with `i ≥ 1`, and `k = -(2^i)` with `i ≥ 1` are handled by the special-case theorems; `k = 1` is excluded by `Erdos479Statement`/`erdos479Statement_iff`.

## `OrderLiftingAndShift.lean`

- `orderOf_k_prime_pow_eq_of_mem_A` and `odd_prime_pow_dvd_k_pow_orderOf_sub_one`: **faithful**. For odd prime `p`, `1 ≤ e`, and `p^e ∣ n ∈ A k`, the equality  
  `orderOf (k : ZMod (p^e)) = orderOf (k : ZMod p)` is correctly proved. The oddness and `e ≥ 1` hypotheses are essential in the intended argument.
- Definitions `oddPrimeOrderLcm`, `liftingExcess`, `outsideOrderIndex`, `wieferichOrderPrimes`: **faithfully encode** the intended `Λ(n)`, `U(n)`, `X(n)`, and `W_k^*`. Empty-support conventions are harmless for `n ∈ A k`.
- `orderOf_k_dvd_outsideOrderIndex_mul_liftingExcess`: **faithful** arithmetic consequence of  
  `orderOf_k_eq_orderOf_two_div_gcd_of_mem_A`.
- `prime_dvd_liftingExcess_imp_mem_wieferichOrderPrimes`: **faithful**. If prime `p ∣ liftingExcess n`, the product bound forces `p^2 ∣ n`, and the exact cap theorem puts `p ∈ wieferichOrderPrimes k`.
- `infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes`: **faithful dichotomy** for `k ∉ {-1,0,1}`. The excluded cases are really needed for nonvanishing of terms like `k^d - 1`.
- `mem_A_prime_dvd_sub_one_of_orderOf_dvd`: **faithful**. The hypothesis `p ≠ 2` is redundant in the proof/use context, but it is explicit, so this is not a hidden weakening.
- `monomial_triangular_order_primeFactors`: **faithful**. The boundary alternative `q = 2 ∧ 2 ∣ n` is correctly separated from membership in `(oddPart n).primeFactors`. The hypothesis `0 < C` is stronger than needed but harmless.
- `finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n`: **passes the key boundary check**. For odd `p ∣ oddPart n`, the hypotheses give  
  `orderOf (2 : ZMod p) ∣ C * n` and `2^n ≡ k [ZMOD p]`, hence `p ∣ k^C - 1`. Thus all odd prime factors lie in the fixed finite set  
  `insert 2 (k^C - 1).natAbs.primeFactors`, and `finite_mem_A_of_primeFactors_subset` bounds exponents. This genuinely removes the `ω_o ≤ R` assumption for the per-prime `d = 1` statement. The conditions `k ≠ 0`, `k ≠ ±1`, and `0 < C` are all essential; with `C = 0` the divisibility condition is vacuous.
- `shift_step_mem_A_iff` and `shift_order_dvd_u_pow_bound`: **faithful**. `Odd M`, `0 < M`, and `s ≤ n` are exactly what make `2` a unit modulo `M` and allow the factorization at exponent `n - s`.
- `finite_ngw_linear_shift_of_not_two_pow`: **faithful**, including the truncated-subtraction boundary: if `n < s`, then `L * (n - s) = 0` in `ℕ`, so those finitely many `n` are absorbed by the `+ s` in the bound. The hypotheses `0 < L` and `1 < u.natAbs` correctly ensure `u^L - 1 ≠ 0`.
- `alekseyev_no_nontrivial_power_cycle`: **faithful but scoped**. The hypotheses `2 ≤ n`, `n + k.natAbs < 2^n`, and `1 ≤ t` are essential. The theorem proves growth/no cycles **through the super-threshold region** for `ngwShift k`; it does not prove a global no-cycle theorem below threshold. The docstring correctly localizes the claim.
- `bang_adjoin_index_bound`: **passes**. For `p ∈ (oddPart n).primeFactors`, `p` is an odd prime, `orderOf (2 : ZMod p) ∣ p - 1`, hence `< p`. With `r = d / gcd d n > 0`, one gets `p ∣ k^r - 1`, and `k ≠ ±1` gives the natAbs bound. No separate `k ≠ 0` hypothesis is needed because `p ∈ (oddPart n).primeFactors` with `n ∈ A k` already rules out the `k = 0` vacuous situation.

## `TransferAndMultiplicity.lean`

- `modEq_pow_prime_pow_from_ge`: **faithful**. The assumption `1 ≤ b` is essential for the binomial lifting step from modulus `p^b` to `p^(b+1)`.
- `exact_power_transfer_zero_iff`: **faithful**. For `1 ≤ m`, `(0:ℤ)^m = 0`; with `t ∈ A 0`, `m*t ∈ A 0` iff `m` is a power of two.
- `exact_power_transfer_mem_A_iff`: **passes the detailed boundary audit**. The statement correctly assumes `c ≠ 0`, `t ∈ A c`, and `1 ≤ m`. Necessity of `Even c` when `2 ∣ m` uses `m*t ≥ 1`. For odd `p ∣ m`, the junk-value issue for `(c : ZMod p)⁻¹` is harmless because the same branch proves `¬ (p:ℤ) ∣ c`. In the reverse direction, the `q = 2`, `r > 0` case correctly uses `r + a ≤ m * v₂(|c|)`, and the odd-prime `a = 0` case correctly uses Frobenius in `ZMod q` followed by lifting from `q^1` down to the needed `q^r`. The condition is genuinely “mod `p` order divides `m`,” not a stronger unstated prime-power condition.
- `power_transfer_infinite_of_infinite_A`: **faithful as conditional**. It assumes infinitely many `t ∈ A c` already satisfying the exact transfer conditions; it does not claim unconditional transfer from `(A c).Infinite` alone.
- `power_transfer_multiplicity_of_pairs`: **minor doc/formal mismatch**. The Lean conclusion proves distinctness and membership in `A (c^m)`, but it does **not** include the `1 < m*t₁` and `1 < m*t₂` conclusions mentioned in the docstring under extra side conditions. The formal theorem is true, but weaker than the prose suggests.
- `primeFactors_two_sub_subset_A_gt_one`: **faithful**; vacuous when `2 - k = 0`.
- `exists_two_gt_one_mem_A_of_not_isPrimePow`: **faithful**. The exclusions `k ≠ 1, 2, 3` are needed for this route: `|2-k|` is `1`, `0`, and `1` respectively. Non-prime-power is correctly converted into at least two distinct prime factors for `|2-k| ≥ 2`.
- `density_one_exists_two_gt_one_mem_A`: **formally faithful pointwise**, but read precisely. The residue split modulo `6` is exhaustive for `Int.emod`: even residues `0,2,4`; residue `5`; and residues `1,3`, where `¬ IsPrimePow (2-k).natAbs` follows from `hnot_gap`. The theorem does **not** itself prove an asymptotic density statement; it proves the pointwise statement outside `k = 1`, `k = 3`, and the prime-power gap. Also, exclusion of `k = 3` is a proof-route exception, not a claim that `A 3` has fewer than two elements `> 1`.
- `two_prime_add_prime_pow_mem_A`: **faithful exact criterion** for distinct primes `p ≠ q` and `r ≥ 1`. Allowing `p = 2` or `q = 2` does not break it.
- `crt_prime_pair_gap_family_mem_A`: **passes**. With `e = e₀ + (q-1)*t`, Fermat gives `p^e ≡ p^e₀` modulo `q` because distinct primes give `p ≠ 0` in `ZMod q`; together with `he_mod`, this yields the second condition in `two_prime_add_prime_pow_mem_A`. Also `p ≠ p*q` is correctly proved from `q > 1`. Boundary remark: the `q = 2` case makes `he_mod` inconsistent, and `p = 2` with odd `q` also makes it inconsistent, so those edges are vacuous; the theorem is nevertheless non-vacuous in general, as shown by `eighty_five_mem_A_two_add_five_pow` and `two_hundred_seventeen_mem_A_two_add_seven_pow`.
- `eighty_five_mem_A_two_add_five_pow` and `two_hundred_seventeen_mem_A_two_add_seven_pow`: **faithful concrete families** using kernel `decide` on small `ZMod` equalities, not `native_decide`.

## Research status

`ProofGen.Erdos479.Erdos479Statement` is defined in `Statement.lean`, with `erdos479Statement_iff` identifying it with the canonical form. In the inspected development, it is proved only from explicit remaining hypotheses, e.g. `erdos_479_reduced_to_H_alt_or_ExpFamAP`, `erdos_479_reduced_to_weakened`, and `erdos_479_reduced_to_remaining`. There is no unconditional theorem in these modules proving `Erdos479Statement`.

**Conclusion:** the three Phase 5 modules are mathematically faithful to their formal statements, with only minor presentation/scope caveats above. Erdős Problem 479 remains open in this development.
