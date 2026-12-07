# Erdős Problem 479 — Phase 5 Independent Referee Reviews

This document summarizes independent verification of the Phase 5 mathematical claims and Lean 4 formalizations across **Antigravity**, **`opencode/tinsel-alpha-free`**, and **`opencode/subq-savant-1.4-free`**.

---

## 1. Machine & Kernel Verification Summary (Post-Final Edit)

- **Full Project Build**: `lake build` -> exit code `0`, `6546 jobs`, zero errors, zero `declaration uses 'sorry'` warnings (only style/lint notes in Lean build logs).
- **Axiom & Trust-Base Audit**: `lake env lean erdos-479-research/formal/AxiomAudit.lean` -> exit code `0`, `159` total audited declarations (`119` Phase 1–4 + `40` Phase 5 additions), every declaration depends strictly on foundational Lean axioms (`[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`). Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.
- **Forbidden Marker Scan**: `Select-String -Path "ProofGen\Erdos479\*.lean" -Pattern "\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bUnsafe\b"` -> single prose match in `SpecialCases.lean:9` (`zero 'sorry' markers`); zero code occurrences.
- **Statement Integrity**: `ProofGen/Erdos479/Statement.lean` untouched (`git diff erdos-479-phase4 -- ProofGen/Erdos479/Statement.lean` empty).
- **Concrete Witness Check**: `python erdos-479-research/research/computations/phase5_scripts/phase5_cycle3_verify.py` -> exit code `0`, wrote `cycle3_verify.json`.

---

## 2. Adversarial OpenCode Formal Referee Review (`W5_Tinsel_Referee`)

- **Agent**: `W5_Tinsel_Referee` (`opencode/tinsel-alpha-free`, `rc=0`, `dt=153.15s`, `12,199` chars)
- **Log**: `erdos-479-research/agent_outputs/phase5/W5_Tinsel_Referee.md`
- **Action Performed by Referee**: Directly inspected `ReductionAudit.lean`, `OrderLiftingAndShift.lean`, and `TransferAndMultiplicity.lean`, plus ran `lake build` (`6546 jobs`) and `#print axioms`.
- **Verdict**: **ACCEPTED — No critical mathematical or Lean formalization error in any of the three Phase 5 modules.**
- **Key Audit Findings**:
  1. `weakened_disjunction_iff_infinite`: Faithful; proves Phase 4 disjunction is equivalent to infinitude because `H_multi_pair_iff_solutionSet_infinite` gives `H_multi_pair k ↔ (solutionSet k).Infinite`.
  2. `erdos_479_reduced_to_H_alt_or_ExpFamAP`: Genuinely avoids the `H_multi_pair` tautology syntactically and structurally; caveat: still conditional on `H_alt k ∨ H_analytic_anchored k ∨ ExpFamAP k` (the theorem name omits the middle `H_analytic_anchored` disjunct, and non-tautological means no internal equivalence to infinitude is proved rather than a formal separation countermodel).
  3. `finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n`: Passes boundary check; removes `ω_o ≤ R` for `d = 1` per-prime `orderOf (2 : ZMod p) ∣ C * n`, with `k ≠ 0`, `k ≠ ±1`, `0 < C` all genuinely needed.
  4. `exact_power_transfer_mem_A_iff`: Passes boundary audit across `2 ∣ m`, `(c : ZMod p)⁻¹` unit safety, and `a = 0` vs `a ≥ 1` LTE lifting from `p^1` / `p^a` to `p^(a+r)`.
  5. **Documented Scope Caveats** (preserved faithfully without inflating claims):
     - `power_transfer_multiplicity_of_pairs`: Lean conclusion proves `m * t₁ ≠ m * t₂ ∧ m * t₁ ∈ A (c^m) ∧ m * t₂ ∈ A (c^m)`; ensuring `1 < m * t₁, 1 < m * t₂` requires extra side conditions not placed into the theorem conclusion.
     - `density_one_exists_two_gt_one_mem_A`: Lean proves the pointwise existence statement for all `k` outside `{1, 3}` and the gap `(k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs`; the asymptotic "natural density `1`" statement follows analytically because prime powers have zero natural density, and is not itself formalized via an analytic density filter.
     - `alekseyev_no_nontrivial_power_cycle`: proves super-threshold strict growth (`2 ≤ n` and `n + k.natAbs < 2^n → ∀ t ≥ 1, n < (ngwShift k)^[t] n`), not global cycle non-existence below threshold.
  6. **Final Target Status**: Confirmed `Erdos479Statement` remains **OPEN**.

---

## 3. Cross-Examination Disagreements & Corrections Resolved During Phase 5

| Item | Origin | Finding / Disagreement | Resolution |
|---|---|---|---|
| `H_multi_pair` circularity | `W1_Tinsel_GroupG_Adversarial` vs Phase 4 prose | `H_multi_pair k ↔ (solutionSet k).Infinite` made Phase 4's reduced disjunction propositionally equivalent to infinitude. | Formalized `weakened_disjunction_iff_infinite` and replaced with non-tautological `erdos_479_reduced_to_H_alt_or_ExpFamAP`. |
| Bare `Q ≡ 1 [MOD D]` twisted cyclotomic claim | `W1_Tinsel_GroupC` vs `W3_SubQ_GroupC_FLTPair` | SubQ found explicit counterexample `p = 19, ζ = 7, D = 3, k = 4, n = 8, Q = 7` refuting Tinsel's sufficient condition. | SubQ proved corrected exact iff `k^(Q - 1) ≡ ζ⁻¹ (mod p)`; verified by Tinsel (`W4_Tinsel_CrossExam_SubQ_Triangular_Twist`) and formalized as `twisted_cyclotomic_mem_iff`. |
| `neg_two_pow_chain_two_val_tail` small-`m` sign | Antigravity Lean proof check | Initial hand formulation assumed `2^a < 2^b * m`, which fails at `a = 4, b = 0, m = 3` (`3 ∈ A (-2^16)`). | Repaired using `d = Int.natAbs ((2^b * m : ℤ) - 2^a)` handling both `2^b * m < 2^a` and `2^a < 2^b * m`; verified computationally & in Lean. |
| `monomial_triangular_order_primeFactors` `q = 2` branch | Lean formalization check | Under `orderOf (2 : ZMod (oddPart n)) ∣ C * n^d`, `q = 2` can divide `n` (`2 ∣ n`) without belonging to `(oddPart n).primeFactors` (e.g. `n = 219 = 3*73`, `C = 6`). | Explicitly separated `q = 2 ∧ 2 ∣ n` disjunct cleanly in `monomial_triangular_order_primeFactors`. |
| Bounded-index subgroup conjecture | `W3_SubQ_GroupC_Subgroup` vs bounded-index intuition | Bounded `[(\mathbb Z/p\mathbb Z)^× : ⟨2⟩] ≤ B` alone does NOT force finiteness (`k = -1, n = 3^a`). | Recorded obstruction accurately; kept finiteness results restricted to `k ∉ {-1, 0, 1}` or bounded outside-support index + `k ∉ {-1, 0, 1}`. |
| `W5_SubQ_Referee` / `W5b_SubQ_Referee` timeouts | Wave 5 OpenCode dispatch | `opencode/subq-savant-1.4-free` timed out (`300s`) on the 3-file full audit (`W5_SubQ_Referee`) and 5-theorem combined check (`W5b_SubQ_Referee`). | OpenCode mathematical derivations were independently contributed by SubQ in Waves 2–4 (`11 OK`), cross-checked by Tinsel (`W4`, `W5`), verified computationally (`cycle3_verify.json`), and machine-checked in Lean 4. |
