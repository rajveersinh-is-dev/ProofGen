# Phase 9 Adversarial Referee Reviews

Four specialized referee passes evaluated all Phase 9 formal Lean 4 modules, computational artifacts, and reports.

---

## 1. Formal Verification & Trust-Base Referee (`PASS`)
- **Scope:** Full `lake build` (`8246` jobs), `AxiomAudit.lean` (`348` audited declarations = `296` baseline + `52` Phase 9 public theorems), forbidden-marker scan, `Statement.lean` integrity diff.
- **Findings:**
  1. Zero `sorry`, `admit`, `oops`, `native_decide`, `ofReduceBool`, `trustCompiler`, or custom axioms anywhere in the repository (`marker_scan_phase9.txt`: `0` code hits; `axiom_audit_phase9.txt`: `0` non-standard axioms).
  2. `Statement.lean` has `0` diff lines relative to baseline `f5b3ecb`.
  3. Style check: minor unused-variable warnings on `_ha` (`not_anchored_reciprocal_pow_two_neg_two_pow`) and `hk2n` (`mersenne_type_mem_A_finite`) do not weaken mathematical hypotheses or soundness; all statements accurately reflect their mathematical content.

---

## 2. Analytic & Prime-Distribution Referee (`PASS`)
- **Scope:** `Phase9ReciprocalOrders.lean` and `Phase9PrimePairConstruction.lean`.
- **Findings:**
  1. `four_pow_sub_dvd_iff_discreteLog` handles `r ∣ k`, subgroup membership `ord_r(k) ∣ ord_r(4)`, and discrete-log uniqueness cleanly without hidden primitive-root assumptions.
  2. `admissibleFourPrimes_infinite_iff` invokes Mathlib's unconditional Dirichlet prime-progression theorem (`Nat.forall_exists_prime_gt_and_zmodEq`) via an explicit modulus `M = ∏_{r ∈ S} r^{v_r(c)+1}(r-1)` (`c = 1 - 4k`), proving infinitude iff `k ∉ {-1, 0, 1}`.
  3. **Honesty gate verified:** No unproved analytic conjectures (Bateman–Horn, Artin's conjecture, short-interval prime factors of `4^p - k`) are assumed or presented as theorems. `ReciprocalFourPrimeSupply` cleanly isolates the remaining prime-in-residue-class gap.

---

## 3. Transfer-Graph & Obstruction Referee (`PASS` after report precision edit)
- **Scope:** `Phase9DirectSeed.lean`, `Phase9TransferExtensions.lean`, `Phase9Obstructions.lean`.
- **Initial Editorial Findings (Resolved):**
  - During cross-check against source lines `Phase9TransferExtensions.lean:46–95, 579–604` and `Phase9DirectSeed.lean:610–625`, draft descriptions in `PHASE9_TRANSFER_GRAPH.md` and `PHASE9_DIRECT_SEED_SEARCH.md` were tightened to match exact Lean signatures (`A(-c)` in `finite_neg_target_multiplicative_domain`, `q = 19` from `3175999 ∈ A(21)` in `twenty_one_no_nontrivial_universal_transfer`, and exact residue pinning in `preseed_cofactor_residue_pinning`).
- **Mathematical Audit:**
  - `not_anchored_reciprocal_pow_two_neg_two_pow` genuinely separates `k = -(2^(2^a))` from solvable parameters.
  - `pure_congruence_obstruction_zmod_units` (`3 ≤ φ(d)`), `mersenne_type_mem_A_finite`, `fermat_type_mem_A_finite`, `self_mul_two_pow_sub_one_mem_A_finite`, and `quartic_reducible_324_counterexample` rigorously close off naive CRT, `m*(2^e ± 1)`, and split-quartic routes.

---

## 4. Computational & Witness Referee (`PASS`)
- **Scope:** `reciprocal_pair_search.py`, `phase9_verify_suite.py`, `phase8_verify_suite.py`, `opencode_probe_log.json`.
- **Findings:**
  1. Every newly reported witness (`k=9`: `2228071`, `16888457`; `k=27`: `174934013`; `k=-29`: `1502261`; `k=6`: `6611474`; `k=10`: `16666`; `k=12`: `167716`, `125714`) and `k = -6` `1030 → 2^{1030}+6` failure is independently machine-verified in Lean 4 AND reproduced in `phase9_verify_suite.py` (`155,122` checks, Exit 0).
  2. OpenCode CLI unavailability (`Free usage limit reached`) is logged accurately without fabricated runs or silent substitutions.
