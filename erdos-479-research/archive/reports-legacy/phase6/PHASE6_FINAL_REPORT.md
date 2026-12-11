# Erdős Problem 479 — Phase 6 Final Research Report (`Operation Lifting Dichotomy`)

- **Project Branch**: `erdos-479-phase6` (branched from `erdos-479-phase5` `7f5b711`)
- **Primary Target Conjecture**: `ProofGen.Erdos479.Erdos479Statement`:
  \[\forall k \in \mathbb Z,\quad k \ne 1 \implies A(k) := \{n \in \mathbb N_{>0} : n \mid 2^n - k\}\text{ is infinite.}\]
- **Remaining Unresolved Domain**: $K_{\mathrm{remaining}} = \mathbb Z \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$.
- **Final Honest Status**: **PARTIALLY SOLVED — `Erdos479Statement` remains OPEN on $K_{\mathrm{remaining}}$.**

---

## 1. Executive Summary & Headline Phase 6 Advances

Phase 6 attacked Phase 5's four structural frontiers (`infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes`, the prime-power multiplicity gap, `d ≥ 2` monomial chains, and exponent-alignment criteria) using parallel OpenCode research (`SubQ Savant` & `Tinsel Alpha`), Python computational verification, and Lean 4 + Mathlib machine verification:

1. **Collapse of the Phase 5 Lifting Dichotomy (`Phase6LiftingDichotomy.lean`)**:
   - Proved **exact equality** `orderOf_k_mod_oddPart_eq_outsideOrderIndex`: for every $n \in A(k)$,
     $$\mathrm{ord}_{n_{\mathrm{odd}}}(k) = X(n) = \frac{\Lambda(n)}{\gcd(\Lambda(n), n)},$$
     via the general arithmetic identity `lcm_div_gcd_eq`.
   - Hence `oddPart n ∣ k ^ outsideOrderIndex n - 1` (`oddPart_dvd_k_pow_outsideOrderIndex_sub_one`), proving unconditionally for $k \notin \{-1, 0, 1\}$ that `{n ∈ A k | outsideOrderIndex n ≤ B}` is **finite** (`finite_mem_A_of_outsideOrderIndex_le`), and therefore:
     $$(A(k)).\mathrm{Infinite} \iff \forall B : \mathbb N,\; \exists n \in A(k),\; B < X(n)$$
     (`infinite_A_iff_unbounded_outsideOrderIndex`).
   - Thus Phase 5's second disjunct (`wieferichOrderPrimes k`) is **strictly redundant** and eliminated from the dichotomy. Exhibited the sharp `k = 0, -1` counterexamples and proved `487 ∈ wieferichOrderPrimes 10` yet `∀ n ∈ A 10, ¬ 487 ∣ n` (`wieferichOrderPrimes_487_mem_and_not_dvd_mem_A_ten`).
   - Added exact LTE prime-power order `orderOf_two_mod_prime_pow`, `single_prime_exponent_le_factorization`, 2-adic parity exclusion `odd_prime_not_dvd_mem_A_of_v2_ord_ne`, and prime-power formula `prime_pow_outsideOrderIndex_eq`.

2. **Prime-Power Gap Classification, Density-1 `≥ 3` Multiplicity & Exact Transfers (`Phase6PrimePowerGap.lean`)**:
   - **Exact Gap Characterization (`gap_iff_abs_two_sub_eq_prime_pow_ge_five`)**: Proved the Phase 5 gap `(k % 6 ∈ {1, 3}) ∧ IsPrimePow |2 - k|` coincides **exactness-for-exactness** with `∃ p ≥ 5 prime, e ≥ 1, |2 - k| = p^e`.
   - **Density-1 `≥ 3` Multiplicity**: Proved `exists_three_gt_one_mem_A_of_omega_ge_three` (`k = 2 ∨ ω(|2-k|) ≥ 3`) and `exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two` (`(Even k ∨ k % 6 = 5) ∧ ω(|2-k|) ≥ 2`) yield $\ge 3$ pairwise distinct elements $> 1$ in $A(k)$ (a density-1 set over $\mathbb Z$).
   - **New `k ≡ 1 (mod 6)` Gap Families & Prime-Power Criteria**: Proved `odd_prime_pow_mem_A_iff` ($p^e \in A(k) \iff p^e \mid 2^{p^{e-1}} - k$), signed CRT AP theorem `crt_prime_pair_gap_family_signed_mem_A`, and concrete `k ≡ 1 (mod 6)` families: `85 ∈ A(2 - 5^m)` (`m % 16 = 12`), `365 ∈ A(2 + 5^m)` (`m % 72 = 15`), and `133 ∈ A(2 - 7^m)` (`m % 3 = 1`).
   - **Exact Negative Power-Transfer IFF & `3^r` Infinitude Transfer**: Proved `exact_neg_power_transfer_mem_A_iff` (characterizing $m t \in A(-c^m)$ via $t = 2^s$, parity, and $\mathrm{ord}_p(2^t c^{-1})/\gcd(\dots, m) = 2$) and **unconditional** infinitude transfer `mod_six_eq_five_pow_three_pow_infinite`: $c \equiv 5 \pmod 6 \implies (A(c)).\mathrm{Infinite} \implies (A(c^{3^r})).\mathrm{Infinite}$.

3. **Exact LTE `p`-adic Law, General `d ≥ 0` Excess-Height Finiteness & Alignment Repair (`Phase6MonomialAndAlignment.lean`)**:
   - **Exact `p`-adic Valuation Law (`padicVal_two_pow_sub_k_dvd_of_mem_A`)**: Soundly repaired SubQ's raw valuation equality claim (catching `k = ±1` and `k = 2^n` gaps), proving $p^{\min(v_p(2^h-1) + v_p(n),\, v_p(k^e-1))} \mid 2^n - k$ alongside $e \mid h$, $h/e = \gcd(h,n)$, and $v_p(n) \le v_p(k^e-1)$.
   - **General `d ≥ 0` Monomial Finiteness (`finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le`)**: Strictly unified Phase 4 (`ω_o ≤ R`) and Phase 5 (`d = 1`) for **every** $d, H \in \mathbb N$ under bounded `ExcessChainBound C n H`, isolating unbounded Zsigmondy square-chains as the exact remaining obstacle for $d \ge 2$.
   - **Dynamical & Alignment Criteria**: Formalized `GoodPrimeStep`/`GoodBlockStep` (`infinite_of_goodBlockStep`), exposed the fatal degeneracy of SubQ's bare non-AP predicate (`bare_NAP_of_odd_mem_A`: any odd `Q ∈ A k` satisfies `NAPBare k`), and proved sufficiency for the repaired `NAPUnbounded` (`ExpFamAP_implies_NAPUnbounded`, `NAPUnbounded_implies_infinite`) and `RecurrenceAlign` (`RecurrenceAlign_implies_infinite`).

---

## 2. Verification & Trust-Base Gates (Executed After Final Edit)

| Check | Command | Exact Result |
|---|---|---|
| Full Project Build | `lake build` | **Exit `0`**, **`6,552` jobs**, zero errors, zero `sorry` warnings |
| Axiom & Trust-Base Audit | `lake env lean erdos-479-research/formal/AxiomAudit.lean` | **Exit `0`**, **`193` audited theorems** (`159` Phase 1–5 + `34` Phase 6); only `[propext]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]` |
| Forbidden Marker Scan | `Select-String -Path "ProofGen\Erdos479\*.lean" -Pattern "\bsorry\b\|\badmit\b|\baxiom\b|\bnative_decide\b|\bUnsafe\b|\bofReduceBool\b|\btrustCompiler\b"` | Single prose match (`SpecialCases.lean:9`); zero code markers |
| Target Statement Integrity | `git diff erdos-479-phase5 -- ProofGen/Erdos479/Statement.lean` | Empty diff (completely untouched) |
| Cycle 1 Probes & Deep Check | `python .../phase6_probes.py`, `python .../phase6_gap_deep_probe.py` | **Exit `0`** (`checked=6596, mismatches=0, dvd_failures=0, crt_hits=216`) |
| Cycle 4 Verification Suite | `python .../phase6_cycle4_verify.py` | **Exit `0`** (`neg_power_transfer: 2976/0`, `mod6_5_three_pow_transfer: 228/0`, `padic_val_law: 3837/0`, `density3_and_omega2: 374/0`, `487 ∈ W_{10}^*`) |

---

## 3. OpenCode Model Utilization Summary

Both required models (`opencode/subq-savant-1.4-free` and `opencode/tinsel-alpha-free`) were configured and dispatched cleanly via `--standalone --auto`:
- **Wave 1 (`wave1_exec_log.json`)**: `9 / 12` completed (`4/6` SubQ Savant, `5/6` Tinsel Alpha; `3` timeouts).
- **Wave 2 (`wave2_exec_log.json`)**: `0 / 12` completed (all 12 exited `rc=1` with `Free usage limit reached`).
- **Wave 3 Referee (`wave3_referee_exec_log.json`)**: `0 / 2` completed (both exited `rc=1` with `Free usage limit reached`).
- **Overall**: `9 / 26` completed (`4/13` SubQ Savant, `5/13` Tinsel Alpha). No substitute models were used; full execution logs are preserved and all formal/mathematical refereeing was completed independently by Antigravity + Lean 4 + Python suites.

See full details in [PHASE6_OPENCODE_MODEL_UTILIZATION.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase6/PHASE6_OPENCODE_MODEL_UTILIZATION.md), [theorem_inventory_phase6.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase6/theorem_inventory_phase6.md), [PHASE6_UNRESOLVED_OBLIGATIONS.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase6/PHASE6_UNRESOLVED_OBLIGATIONS.md), and [phase6_referee_reviews.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/reviews/phase6_referee_reviews.md).
