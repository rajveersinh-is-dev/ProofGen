# Phase 7 — Independent Adversarial Referee Reviews

Because external OpenCode models (`opencode/subq-savant-1.4-free` and `opencode/tinsel-alpha-free`) had exhausted free quota (`0/12` completed), independent adversarial review was conducted across two dedicated Antigravity `research` subagent panels covering all four referee roles (`0f00076b` for Referees 1 & 2; `aea09cb2` for Referees 3 & 4), followed by Lean 4 kernel verification and Python suite validation.

---

## 1. Referee 1 (Logical Validity) & Referee 2 (Number-Theoretic Validity) — Panel `0f00076b`

| Candidate Theorem Group | Verdict | Key Edge Cases & Findings Verified |
|---|---|---|
| `legendre_two_mul_k_eq_one_of_odd_dvd_mem_A` | **PASS** | Verified `n = 0` excluded (`n ∈ A k → 0 < n`), `p ∣ k` excluded (`not_dvd_of_mem_A_of_odd_prime_dvd_k`), negative `k` (`(-1 : ℤ) % 2 = 1`), and `k = 1` vacuity. |
| `mod_six_eq_five_pow_quad_chain_mem_A` & `infinite` | **PASS** | Verified `c = -1` (`Odd m → (-1)^m = -1 ≠ 1`), `c^m % 6 = 5 ≠ 1`, `q = 2` excluded by `Odd m`, `q = 3` handled via `2^t ≡ 2 ≡ c (mod 3)`, and `q ≠ 3` via `2^t c^{-1} = (2c) * (2^s c^{-1})^2`. |
| `even_order_power_transfer_mem_A` & `infinite` | **PASS** | Verified `c = 0` and `m = 0` explicitly excluded, `Even (c^m) → c^m ≠ 1`, and `orderOf (2 : ZMod p) ∣ m ∧ orderOf (c : ZMod p) ∣ m` strictly generalizes `p - 1 ∣ m`. |
| `finite_neg_power_transfer_domain` | **PASS** | Verified `c ≠ 0` and `1 ≤ m` match `exact_neg_power_transfer_mem_A_iff`, `t = 2^s ∣ c` via `two_pow_dvd_k_of_mem_A`, bounding `{t ∈ A c | m * t ∈ A (-(c^m))} ⊆ Iic c.natAbs` (even at `m = 1`). |
| `excessEdge_lt_and_dvd_outsideOrderIndex` & `excessChain_length_bound_of_mem_A` | **PASS** | Verified even at `C = 0` and `n = 0` (`outsideOrderIndex 0 = 1`), empty/singleton chains (`3^0 = 1 ≤ outsideOrderIndex n`), and `l.dropLast` distinctness giving `l.length ≤ ω(X(n)) + 1`. |
| `mem_A_neg_two_of_odd_eq_one`, `not_NAPUnbounded_neg_two`, `odd_k_NAPUnbounded_iff_infinite` | **PASS** | **Referee Optimization Adopted**: Referee `0f00076b` noted `mem_A_neg_two_of_odd_eq_one` reuses `two_pow_mul_odd_gt_one_not_mem_neg_two_pow` at `a = 0`, and `odd_k_NAPUnbounded_iff_infinite` holds at `k = 1` too (both sides false) without needing `k ≠ 1`. |

---

## 2. Referee 3 (Construction Validity) & Referee 4 (Formalization Validity) — Panel `aea09cb2`

| Reviewed Target | Verdict | Exact Catch / Verification Result |
|---|---|---|
| Inherited `ReductionAudit.lean` (`lines 863, 919–920`) | **REJECT (initial) → FIXED** | Caught exact causes of `lake build` failure: `Nat.sub_add_cancel` needed `Nat.one_le_pow r 3 (by norm_num)` instead of `pow_pos (by norm_num) r`; `Nat.dvd_sub'` does not exist in Lean 4 v4.36.0 (`Nat.dvd_sub` required). Both repaired and verified by `lake build`. |
| Inherited `BridgeLiftingTransfer.lean` & `TrackFAnalyticDynamics.lean` | **PASS (with fixes & docstring note)** | Confirmed 0 duplicate names, 0 `sorry`/axioms, untouched `Erdos479Statement`. Noted `BridgeLiftingTransfer.lean` had 3 minor elaboration fixes needed (lines 154, 193, 199) and its docstring items 4–6 were unimplemented in the draft; repaired compilation and wired both into `Main.lean` & `AxiomAudit.lean`. |
| `three_sols_two_sub_five_pow_mod_144` & `three_sols_two_add_five_pow_mod_592` | **PASS (with scope guard)** | Arithmetic verified modulo `5, 17, 37, 149` and mod 6 (`1` vs `3`). Confirmed docstrings explicitly state **parameter-family multiplicity**, NOT fixed-`k` infinitude. |
| `odd_gt_one_exists_lt_aligned` | **PASS** | Verified `orderOf (2 : ZMod Q) < Q` (`totient_lt`) and `¬ orderOf (2 : ZMod Q) ∣ Q` via `p = Q.minFac` (`1 < orderOf (2 : ZMod p) ∣ p - 1`), ensuring `0 < Q % d < Q` unconditionally. |
| `gap_coprime_six_mem_A` & `gap_four_way_classification` | **PASS (with `Int.emod` guard)** | Verified Lean 4 `Int.emod` maps negative `k` to `{0..5}` matching `gap_iff_abs_two_sub_eq_prime_pow_ge_five`, and verified `k = 1, 3` guards are respected. |

---

## 3. Final Referee Verdict
All **24** new Phase 7 theorems and **25** repaired/audited inherited declarations passed all 4 referee checks and Lean 4 kernel verification (`lake build` exit `0`, `AxiomAudit.lean` exit `0`, foundational axioms only).
