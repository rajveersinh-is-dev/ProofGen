# ProofGen — Erdős Problem 479 Status

- **Conjecture**: `ProofGen.Erdos479.Erdos479Statement` (`∀ k : ℤ, k ≠ 1 → (solutionSet k).Infinite`, where `solutionSet k = {n > 0 : n ∣ 2^n - k}`).
- **Current Phase Completed**: **Phase 6 (`Operation Lifting Dichotomy`, branch `erdos-479-phase6`)**.
- **Conjecture Verdict**: **OPEN on $K_{\mathrm{remaining}} = \mathbb Z \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$.**

## Verification Snapshot (Latest Run)
- `lake build`: **Exit `0`**, **`6,552` jobs**, zero errors, zero `sorry` warnings.
- `lake env lean erdos-479-research/formal/AxiomAudit.lean`: **Exit `0`**, **`193` audited theorems** (`159` Phases 1–5 + `34` Phase 6), foundational axioms only (`[propext]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`).
- `ProofGen/Erdos479/Statement.lean`: Untouched (`git diff erdos-479-phase5 -- ProofGen/Erdos479/Statement.lean` empty).
- Forbidden markers: zero code occurrences across `ProofGen/Erdos479/*.lean`.

## Phase 6 Key Formalized Advances
1. **Lifting Dichotomy Collapse** ([Phase6LiftingDichotomy.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6LiftingDichotomy.lean)): `orderOf_k_mod_oddPart_eq_outsideOrderIndex` (`ord_{n_odd}(k) = X(n)`), `finite_mem_A_of_outsideOrderIndex_le`, `infinite_A_iff_unbounded_outsideOrderIndex` (eliminating `wieferichOrderPrimes`), `wieferichOrderPrimes_487_mem_and_not_dvd_mem_A_ten`, exact LTE `orderOf_two_mod_prime_pow`, `odd_prime_not_dvd_mem_A_of_v2_ord_ne`.
2. **Prime-Power Gap & Transfers** ([Phase6PrimePowerGap.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6PrimePowerGap.lean)): `gap_iff_abs_two_sub_eq_prime_pow_ge_five`, `exists_three_gt_one_mem_A_of_omega_ge_three`, `exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two`, `odd_prime_pow_mem_A_iff`, `k ≡ 1 (mod 6)` families (`85`, `365`, `133`), `exact_neg_power_transfer_mem_A_iff`, and `mod_six_eq_five_pow_three_pow_infinite`.
3. **LTE Valuation Law, `d ≥ 0` Monomial Chains & Alignment** ([Phase6MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6MonomialAndAlignment.lean)): `padicVal_two_pow_sub_k_dvd_of_mem_A`, `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le` (all `d : ℕ`), `GoodPrimeStep`/`GoodBlockStep`, `bare_NAP_of_odd_mem_A`, `NAPUnbounded_implies_infinite`, `RecurrenceAlign_implies_infinite`.

## Key Reports
- [PHASE6_FINAL_REPORT.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/reports/PHASE6_FINAL_REPORT.md)
- [PHASE6_PROGRESS_REPORT.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/reports/PHASE6_PROGRESS_REPORT.md)
- [PHASE6_OPENCODE_MODEL_UTILIZATION.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase6/PHASE6_OPENCODE_MODEL_UTILIZATION.md)
- [theorem_inventory_phase6.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase6/theorem_inventory_phase6.md)
- [phase6_referee_reviews.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/reviews/phase6_referee_reviews.md)
