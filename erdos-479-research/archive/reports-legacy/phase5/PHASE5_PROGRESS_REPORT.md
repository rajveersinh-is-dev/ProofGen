# Erdős Problem 479 — Phase 5 Progress Report

- **Branch**: `erdos-479-phase5` (branched from `erdos-479-phase4` `f855cd9`, which remains untouched)
- **Target Conjecture**: `ProofGen.Erdos479.Erdos479Statement` (`∀ k : ℤ, k ≠ 1 → (solutionSet k).Infinite`)
- **Overall Mathematical Status**: **PARTIALLY SOLVED — Target `Erdos479Statement` remains OPEN on $K_{\mathrm{remaining}}$**
- **Lean Verification**: `lake build` (`6546` jobs, exit `0`, zero `sorry`), `AxiomAudit.lean` (`159` audited declarations, standard Lean axioms only)

---

## Cycle Timeline Summary

1. **Cycle A — Baseline & Phase 4 Reduction Audit**:
   - Reproduced Phase 4 baseline on `f855cd9` (`6540` jobs, `119` audited declarations, exit `0`, zero `sorry`).
   - Audited `erdos_479_reduced_to_weakened` and formalized `weakened_disjunction_iff_infinite`: `H_multi_pair k ↔ (solutionSet k).Infinite` makes the Phase 4 disjunction propositionally equivalent to the conclusion on $k \ne 1$.
   - Corrected `H_seeded(-2^i)` status (`NegTwoPow.lean` already covers all `i ≥ 1` including `i = 2^a` via `H_seeded_neg_two_pow`) and fixed the small-$m$ tail edge case (`3 ∈ A(-2^{16})`) in `neg_two_pow_chain_two_val_tail`.

2. **Cycle B — Computational Exploration & Multi-Wave OpenCode Parallel Dispatch (Waves 1–2)**:
   - Probed chains in $[2, 2\times 10^5]$ and $[2, 10^6]$, 51 gap cases ($k \equiv 1, 3 \pmod 6$, $|2-k| = p^m$: 37 have $\ge 2$ solutions $\le 10^6$, 14 have 1, `k=3` has 0 in $[2,10^6]$), `151` FLT divisor hits (`cycle1_flt_chains.json`), and `W_k^*` primes $\le 5000$ (`cycle2_deep_probes.json`).
   - Verified both mandatory OpenCode models (`opencode/subq-savant-1.4-free` and `opencode/tinsel-alpha-free`) using `--standalone` and isolated per-agent markdown output files.

3. **Cycle C — Bottleneck Elimination Research Across Groups A–F (Waves 2–4)**:
   - Formalized König rank-1 seed equivalence (`H_fs1_implies_H_seeded`) and the non-tautological replacement `erdos_479_reduced_to_H_alt_or_ExpFamAP`.
   - Formalized general `P`-finset FLT divisor equivalence (`flt_divisor_finset_mem_A_iff`) and refuted/repaired twisted cyclotomic congruence (`twisted_cyclotomic_mem_iff`).
   - Established N2 (`orderOf_k_prime_pow_eq_of_mem_A`), N3 Lifting Dichotomy (`infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes`), N4 Triangularity & unconditional `d = 1` removal of $\omega_o \le R$ (`finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n`).
   - Formalized Group E sharp NGW shift threshold (`shift_order_dvd_u_pow_bound`), linear-shift finiteness (`finite_ngw_linear_shift_of_not_two_pow`), Alekseyev super-threshold no-cycle theorem (`alekseyev_no_nontrivial_power_cycle`), and Bang index bound (`bang_adjoin_index_bound`).

4. **Cycle D & E — Exact Power Transfer, Density-1 Multiplicity & Gap Families + Lean 4 Verification**:
   - Formalized `exact_power_transfer_mem_A_iff`, `exact_power_transfer_zero_iff`, `density_one_exists_two_gt_one_mem_A`, `crt_prime_pair_gap_family_mem_A`, `eighty_five_mem_A_two_add_five_pow`, and `two_hundred_seventeen_mem_A_two_add_seven_pow`.
   - Integrated `ReductionAudit.lean`, `OrderLiftingAndShift.lean`, and `TransferAndMultiplicity.lean` into `ProofGen.lean`, `Main.lean`, and `AxiomAudit.lean`; `lake build` (`6546` jobs) and `AxiomAudit.lean` (`159` declarations) passed with exit `0`.

5. **Cycle F — Independent Computational & OpenCode Referee Verification**:
   - Executed `phase5_cycle3_verify.py` (exit `0`) checking all concrete witnesses across `[-500, 500]` and `c = 4, t = 4`, `c = 5, t = 3`, `k = 2 + 5^m`, `k = 2 + 7^m`, `k = -2^{16}`, and Bang index bounds.
   - Dispatched Wave 5 independent OpenCode referees (`W5_SubQ_Referee` & `W5_Tinsel_Referee`) over all three new Lean modules.
