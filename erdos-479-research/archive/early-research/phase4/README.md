# Phase 4 — Operation Universal Construction (`erdos-479-phase4`)

**Status:** `PARTIAL RESULTS — OPEN` (`Erdos479Statement` remains **`OPEN`** on $K_{\mathrm{remaining}}$)  
**Toolchain:** Lean `v4.36.0` / Mathlib `v4.36.0` (`6540 jobs`, exit `0`, **119 audited declarations**, standard axioms only)  
**Branch:** `erdos-479-phase4` (branched from `erdos-479-phase3` commit `573e2f6`)

---

## Directory Index

- **Repaired Obstructions:** [repaired_obstructions.md](repaired_obstructions.md)
- **Lean 4 Modules Added in Phase 4:**
  - `ProofGen/Erdos479/WeakenedReductions.lean` (`not_H_adjoin_*`, `not_H_pair_zero`, `not_T3_of_two_pow_gt_natAbs`, `H_seeded_*`, `H_multi_pair`, `H_anchor_pair`, `H_analytic*`, `erdos_479_reduced_to_weakened`)
  - `ProofGen/Erdos479/CyclotomicObstructions.lean` (`finite_mem_A_of_bounded_index_outside_support`, formalized Props 2.1/3.1/4.1, `finite_mem_A_of_linear_order_dvd_iff`, `finite_mem_A_of_linear_order_dvd_v2_gcd`, `finite_mem_A_of_geometric_progression`, `orderOf_two_dvd_oddPart_pow_imp_eq_one`, `oddPart_minFac_dvd_of_orderOf_two_dvd_mul_pow`, `finite_mem_A_of_orderOf_two_dvd_mul_oddPart`, `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le`)
  - `ProofGen/Erdos479/SubclassClassification.lean` (`orderOf_k_eq_orderOf_two_div_gcd_of_mem_A`, `finite_mem_A_lt_two_large_order_*`, `non_coprime_*_mul_mem_A_iff`, `two_stage_crt_repair_compat_iff`, `A_inter_omegaO_eq_one_empty_iff` (`{3, 6}` Theorem), `even_base_unified_power_transfer_*`, `even_base_two_pow_transfer_*`, `even_or_odd_power_transfer_*`, `odd_prime_pow_transfer_mem_A`, `even_ne_zero_exists_two_gt_one_mem_A`, `mod_six_eq_five_exists_two_gt_one_mem_A`)
  - Visibility exports in `TwoPrimeStructure.lean` (`insideCofactor_le_max`) and `StructuralBarriers.lean` (`orderOf_two_dvd_pred_and_pow_sub_one`)
- **Research Group & Track Reports (`../../agent_outputs/phase4/`):**
  - Cycle 1 Group A (`H_adjoin` critique & weakened criteria): [cycle1_groupA_hadjoin.md](../../agent_outputs/phase4/cycle1_groupA_hadjoin.md)
  - Cycle 1 Groups B & E (Aurifeuillean generalization & Capelli/cyclotomic obstructions): [cycle1_groupBE_aurifeuillean_obstructions.md](../../agent_outputs/phase4/cycle1_groupBE_aurifeuillean_obstructions.md)
  - Cycle 1 Groups C & F (Multi-prime constructions & valuation/order laws): [cycle1_groupCF_multiprime_orders.md](../../agent_outputs/phase4/cycle1_groupCF_multiprime_orders.md)
  - Cycle 1 Groups D & G (Global parameterizations & recurrence invariants): [cycle1_groupDG_parameterization_recurrences.md](../../agent_outputs/phase4/cycle1_groupDG_parameterization_recurrences.md)
  - Cycle 1 Group H (Domain classification & `{3, 6}` theorem): [cycle1_groupH_classification.md](../../agent_outputs/phase4/cycle1_groupH_classification.md)
  - Cycle 2 Track 1 (Refutation of $T_3$ & analytic reductions): [cycle2_track1_breakthrough_analytic.md](../../agent_outputs/phase4/cycle2_track1_breakthrough_analytic.md)
  - Cycle 2 Track 2 (Monomial bridges & Capelli closure audit): [cycle2_track2_obstruction_audit.md](../../agent_outputs/phase4/cycle2_track2_obstruction_audit.md)
  - Cycle 2 Track 3 (Transfers & $\pm 2^i$ boundaries audit): [cycle2_track3_transfers_audit.md](../../agent_outputs/phase4/cycle2_track3_transfers_audit.md)
  - Cycle 4 Analysis (Conditional conjectures, multiplicity bounds, covering obstructions & mixed LTE transfers): [cycle4_conditional_covering_transfers.md](../../agent_outputs/phase4/cycle4_conditional_covering_transfers.md)
- **Computations (`../computations/`):**
  - OpenCode model probe: `phase4_scripts/probe_opencode.py` (confirmed all 12 `opencode` models quota-limited / unavailable)
  - Cycle 1 probes: `phase4_scripts/phase4_cycle1_probes.py` & `phase4_results/cycle1_probes.json`
  - Cycle 2 exact multi-prime & transfer verification: `phase4_scripts/phase4_cycle2_probes.py` & `phase4_results/cycle2_probes.json`
  - Cycle 4 exact `K_remaining ∩ [-25, 25]` profiles & LTE transfers: `phase4_scripts/phase4_cycle4_probes.py` & `phase4_results/cycle4_probes.json`
- **Reviews:** [../reviews/phase4_referee_reviews.md](../reviews/phase4_referee_reviews.md)
