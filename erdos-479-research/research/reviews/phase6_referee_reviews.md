# Erdős Problem 479 — Phase 6 Independent Referee Reviews

This document records the verification, mathematical cross-examination, adversarial catches, and kernel audit for Phase 6 across **Antigravity**, **`opencode/subq-savant-1.4-free`**, and **`opencode/tinsel-alpha-free`**.

---

## 1. Machine & Kernel Verification Summary

- **Full Project Build**: `lake build` -> exit code `0`, **`6,552` jobs**, zero errors, zero `declaration uses 'sorry'` warnings.
- **Axiom & Trust-Base Audit**: `lake env lean erdos-479-research/formal/AxiomAudit.lean` -> exit code `0`, **`193` audited declarations** (`159` Phase 1–5 + `34` Phase 6 theorems), depending strictly on foundational axioms (`[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`). Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.
- **Forbidden Marker Scan**: `Select-String -Path "ProofGen\Erdos479\*.lean" -Pattern "\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bUnsafe\b|\bofReduceBool\b|\btrustCompiler\b"` -> single prose match (`SpecialCases.lean:9`), zero code markers.
- **Statement Integrity**: `git diff erdos-479-phase5 -- ProofGen/Erdos479/Statement.lean` empty.
- **Computational Checks**:
  - `phase6_probes.py` -> exit `0`
  - `phase6_gap_deep_probe.py` -> exit `0` (`checked=6596, mismatches=0, dvd_failures=0, crt_hits=216`)
  - `phase6_cycle4_verify.py` -> exit `0` (`neg_power_transfer: 2976/0`, `mod6_5_three_pow_transfer: 228/0`, `padic_val_law: 3837/0`, `density3_and_omega2: 374/0`, `487 ∈ W_{10}^*`)

---

## 2. Adversarial Catches & Mathematical Corrections Resolved in Phase 6

1. **Refutation of Bare Non-AP Condition (`NAPBare`)**:
   - *Source*: `W1_SubQ_TrackD_Alignment` proposed a non-AP condition `NAP(k)` requiring infinitely many `s ∈ S` with some odd `Q ∣ 2^s - k` and congruence `Q ≡ s [MOD ord_{p^e}(2)]`, without requiring `Q` to grow unboundedly.
   - *Catch & Formal Refutation*: Antigravity observed and formalized `bare_NAP_of_odd_mem_A` showing ANY single odd `Q ∈ A(k)` satisfies `NAPBare k` along `s_t = Q + t * ord_Q(2)`, even if `A(k)` were finite.
   - *Resolution*: Repaired to `NAPUnbounded k` (`∀ B, ∃ s Q, B < Q ∧ ...`) and recursive `RecurrenceAlign k`, proved sufficient in `NAPUnbounded_implies_infinite` and `RecurrenceAlign_implies_infinite`.

2. **Soundness Bounds on SubQ's `p`-adic Valuation Formula (`padicVal_two_pow_sub_k_dvd_of_mem_A`)**:
   - *Source*: `W1_SubQ_TrackF_LTE_pAdic` conjectured an equality formula for `v_p(2^n - k)` across `n ∈ A(k)` without excluding `k = ±1` or `k = 2^n`.
   - *Catch*: If `k = 2^n`, `2^n - k = 0` (`v_p(0) = 0` by `Nat.factorization` convention, making `=` fail); for `k = ±1`, `k^e - 1 = 0`.
   - *Resolution*: Formalized exact divisibility `padicVal_two_pow_sub_k_dvd_of_mem_A` with explicit `hk1 : k ≠ 1`, `hkm1 : k ≠ -1`, plus `e ∣ h`, `h / e = Nat.gcd h n`, and `n.factorization p ≤ (k^e - 1).natAbs.factorization p`.

3. **Edge-Case Audit of Phase 5 Lifting Dichotomy Collapse**:
   - *Catch*: `finite_mem_A_of_outsideOrderIndex_le` requires `k ∉ {-1, 0, 1}`: counterexamples are `k = 0` (`n = 2^a`, `X(2^a) = 1`) and `k = -1` (`n = 3^a`, `X(3^a) = 2`).
   - *Witness*: Confirmed `487 ∈ wieferichOrderPrimes 10` does NOT divide any `n ∈ A(10)` (`wieferichOrderPrimes_487_mem_and_not_dvd_mem_A_ten`), via an explicit kernel-checked squaring chain mod `487^2 = 237169` and order check mod `487`.

4. **Edge Cases in Density-1 `≥ 3` Multiplicity & Exact Negative Transfer**:
   - *Density-1 `≥ 3` Check*: Confirmed explicit handling of `k = 4` (`(4 - k).natAbs = 0` excluded because `(2 - 4).natAbs = 2` has `< 2` prime factors) and `k = 6` (`(4 - 6).natAbs = 2` excluded because `(2 - 6).natAbs = 4` has `< 2` prime factors) in `exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two`.
   - *Negative Transfer Check*: Confirmed in `exact_neg_power_transfer_mem_A_iff` why `t = 2^s` appears symmetrically: for `t ∈ A c`, odd `p ∣ m` has `p ∣ 2^{m t} + c^m` iff `(2^t c⁻¹)^m ≡ -1 [ZMOD p]`, while `2^a ∣ m t → 2^a ∣ c^m` forces `t` to have no odd prime factors unless compensated, which collapses via `2^{v_2(t) + v_2(m)}`.

5. **OpenCode Wave 3 Referee Quota Note**:
   - Wave 3 attempted two OpenCode referee checks (`W3_SubQ_Referee`, `W3_Tinsel_Referee`) logged in [wave3_referee_exec_log.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/computations/phase6_results/wave3_referee_exec_log.json); both returned `rc=1` (`Free usage limit reached`). Independent mathematical and formal refereeing was completed in full by Antigravity and machine-verified by the Lean 4 kernel (`6,552` jobs, `193` audited declarations).

---

## 3. Documented Scope Caveats & Final Verdict

- **Analytic Density Statement**: `exists_three_gt_one_mem_A_of_omega_ge_three` and `exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two` formalize the exact arithmetic sufficiency conditions; the "density `1`" phrasing uses the standard analytic fact that `{k : ω(|2-k|) ≤ 2}` has natural density `0`.
- **Lean 4 Kernel Soundness**: **ACCEPTED** (`193/193` declarations clean on foundational axioms).
- **Conjecture Status**: `Erdos479Statement` remains **OPEN** on `K_remaining`.
