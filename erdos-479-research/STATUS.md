# ProofGen — Erdős Problem 479 Status

- **Conjecture**: `ProofGen.Erdos479.Erdos479Statement` (`∀ k : ℤ, k ≠ 1 → (solutionSet k).Infinite`, where `solutionSet k = {n > 0 : n ∣ 2^n - k}`).
- **Current Phase Completed**: **Phase 7 (`Operation Unbounded Lift`, branch `erdos-479-phase7`)**.
- **Conjecture Verdict**: **OPEN on $K_{\mathrm{remaining}} = \mathbb Z \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$** (Phase 7 Outcome: **B. Substantial Partial Progress**).

## Verification Snapshot (Latest Run)
- `lake build`: **Exit `0`**, **`6,562` jobs**, zero errors, zero `sorry` warnings.
- `lake env lean erdos-479-research/formal/AxiomAudit.lean`: **Exit `0`**, **`242` audited theorems** (`193` Phases 1–6 committed + `25` inherited Phase 6 drafts repaired/audited + `24` Phase 7), foundational axioms only (`[propext]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`).
- `ProofGen/Erdos479/Statement.lean`: Untouched (`git diff cb7f876 -- ProofGen/Erdos479/Statement.lean` empty).
- Forbidden markers: zero code occurrences across `ProofGen/Erdos479/*.lean`.

## Phase 7 Key Formalized Advances
1. **Tracks A & E** ([Phase7UnboundedLiftAndTrackE.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean)): `legendre_two_mul_k_eq_one_of_odd_dvd_mem_A`, `legendre_two_mul_k_eq_one_of_reciprocal_pair`, `orderOf_k_dvd_outsideOrderIndex`, `carmichael_alignment_mem_A`, `finite_carmichael_alignment_s_one`.
2. **Track B** ([Phase7PrimePowerGap.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7PrimePowerGap.lean)): `gap_coprime_six_mem_A`, `gap_four_way_classification`, 3-witness CRT gap progressions (`three_sols_two_sub_five_pow_mod_144`, `three_sols_two_add_five_pow_mod_592`), generalized `c ≡ 5 (mod 6)` quadratic-chain power transfer (`mod_six_eq_five_pow_quad_chain_infinite`, `mod_six_eq_five_pow_three_mul_seven_infinite`), sharp order-based even transfer (`even_order_power_transfer_infinite`), and negative-transfer impossibility (`finite_neg_power_transfer_domain`).
3. **Tracks C & D** ([Phase7MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7MonomialAndAlignment.lean)): `excessEdge_lt_and_dvd_outsideOrderIndex`, `excessChain_pairwise_lt`, `excessChain_length_bound_of_mem_A`, `excessChainBound_outsideOrderIndex_of_mem_A`, `mem_A_neg_two_of_odd_eq_one`, `not_NAPUnbounded_neg_two`, `not_ExpFamSeq_neg_two`, `odd_k_NAPUnbounded_iff_infinite`, `odd_gt_one_exists_lt_aligned`.

## Key Reports
- [PHASE7_FINAL_REPORT.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/PHASE7_FINAL_REPORT.md)
- [PHASE7_PROGRESS_REPORT.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/PHASE7_PROGRESS_REPORT.md)
- [PHASE7_BASELINE_AUDIT.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/PHASE7_BASELINE_AUDIT.md)
- [PHASE7_VERIFICATION_REPORT.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/PHASE7_VERIFICATION_REPORT.md)
- [PHASE7_OPENCODE_MODEL_UTILIZATION.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/PHASE7_OPENCODE_MODEL_UTILIZATION.md)
- [PHASE7_REFEREE_REVIEWS.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/PHASE7_REFEREE_REVIEWS.md)
