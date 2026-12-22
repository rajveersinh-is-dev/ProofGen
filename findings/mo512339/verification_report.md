# Verification Report: ProofGen (MathOverflow Question 512339)

**Date**: December 22, 2026  
**Status**: **Formally verified in Lean under the documented trust base.** (Outcome for MO 512339 overall: **Partially solved** — general-$n$ Question 1 remains open.)

---

## 1. Environment & Versions

- **Lean version**: `Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)` (`lean-toolchain`: `leanprover/lean4:v4.37.1`)
- **Mathlib version**: `mathlib4` tag `v4.37.1`, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (pinned in `lakefile.toml` and `lake-manifest.json`)
- **Lake configuration**: `ProofGen` library importing `Defs`, `UnfairReduction`, `AsymptoticUpperBound`, `CaseN1`, `CaseBinomial`, and `CaseN2`

---

## 2. Build Verification

- **Command**: `export PATH="$HOME/.elan/bin:$PATH" && lake build`
- **Result**: `Build completed successfully (18461 jobs).`
- **Exit code**: `0`
- **Modules built**:
  - `ProofGen.Defs` (0 errors, 0 non-module warnings)
  - `ProofGen.UnfairReduction` (0 errors, 0 non-module warnings)
  - `ProofGen.AsymptoticUpperBound` (0 errors, 0 non-module warnings)
  - `ProofGen.CaseN1` (0 errors, 15 benign unused-tactic linter hints on lines 253, 256, 300, 320, 346, 378, 380, 420, 421)
  - `ProofGen.CaseBinomial` (0 errors, 0 non-module warnings)
  - `ProofGen.CaseN2` (0 errors, benign unused-tactic / unused-simp-arg linter hints on lines 48, 314, 322, 331, 339, 368, 376, 383, 391, 430, 438)
- **Package-level warning**: Lean `v4.37.1` emits `warning: ProofGen/Defs.lean: imports Mathlib from package mathlib, which is designed for use with the module system; consider adding module to the start of this file`. This does not affect kernel soundness or axiom dependencies.

---

## 3. Axiom Audit (`scripts/audit.lean`)

- **Command**: `export PATH="$HOME/.elan/bin:$PATH" && lake env lean scripts/audit.lean`
- **Exit code**: `0`
- **Expected trust base**: subset of `[propext, Classical.choice, Quot.sound]`
- **Observed output**: **Every single one of the 35 audited theorems depends exclusively on `[propext, Classical.choice, Quot.sound]`.** Zero occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.

| Module | Theorem | Axioms |
|---|---|---|
| `Defs` | `two_mul_defect`, `defect_nonneg`, `defect_smul`, `defect_rev`, `defect_padRight`, `defect_eq_zero_iff`, `sum_conv`, `defect_le_sum_mul_sq`, `defect_eq_sum_mul_sq` | `[propext, Classical.choice, Quot.sound]` |
| `UnfairReduction` | `defect_eq_zero_iff_isBinaryMultiple`, `toPoly_conv`, `isBinary_of_isBinary_conv_left`, `unfair_zero_one_of_defect_ineq` | `[propext, Classical.choice, Quot.sound]` |
| `AsymptoticUpperBound` | `defect_asymTestVec`, `defect_asymTestVec_pos`, `defect_conv_asymTestVec_le`, `asymptotic_upper_bound`, `asymptotic_upper_bound_eventually` | `[propext, Classical.choice, Quot.sound]` |
| `CaseN1` | `muellerCubic_strictMono`, `muellerCubic_C1Star`, `eq_C1Star_of_muellerCubic_eq_zero`, `C1Star_bounds`, `case_n1_ineq`, `case_n1_sharp`, `case_n1_eight` | `[propext, Classical.choice, Quot.sound]` |
| `CaseBinomial` | `pointwise_regime1`, `pointwise_regime2`, `cyclic_fixed_mean_ineq`, `cyclic_binom_unit_ineq`, `cyclic_binom_ineq`, `defect_alternating`, `cyclic_binom_sharp`, `noncyclic_one_m_ineq` | `[propext, Classical.choice, Quot.sound]` |
| `CaseN2` | `unfair_deg2_of_defect_zero`, `case_n2_exists` | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Placeholder & Forbidden-Construct Audit

- **Command**: `rg -n "(sorry|admit|oops|axiom |unsafe |believe_me|native_decide|implemented_by|@\[extern|set_option.*check)" ProofGen/ ProofGen.lean`
- **Exit code**: `1` (zero matches)
- **Result**: No placeholders, custom axioms, `unsafe` code, `native_decide`, compiler overrides, or disabled checks anywhere in the formalization.

---

## 5. Statement-Correspondence Review

Each formalized theorem was audited directly against MathOverflow Question 512339 (2026-06-16):

| Mathematical Statement | Lean Theorem | Correspondence Check |
|---|---|---|
| $F(v) = (\sum v_k)(\sum v_k^3) - (\sum v_k^2)^2 = \sum_{i<j} v_i v_j (v_i - v_j)^2$ | `ProofGen.defect`, `ProofGen.two_mul_defect` | Exact. `two_mul_defect` proves $2F(v) = \sum_{i,j} v_i v_j (v_i - v_j)^2$; diagonal terms vanish and unordered pairs appear twice. |
| $(x * y)_k = \sum_{i+j=k} x_i y_j$ matching $P_x P_y = P_z$ | `ProofGen.conv`, `ProofGen.toPoly_conv` | Exact. Verified against `Polynomial` multiplication in `ℝ[X]`. |
| $(x *_{\mathrm{cyc}} y)_k = x_0 y_k + x_1 y_{(k-1)\bmod m}$ | `ProofGen.cyclic_binom_ineq` | Exact. In `Fin m` (`[NeZero m]`), `k - 1` is subtraction modulo `m`; covers all $m \ge 1$ (stronger than $N > 2n + 1 = 3$). |
| Theorem 1: $C_1^* F(x) F(y) \le F(x * y)$ for all $x, y \in \mathbb{R}_{\ge 0}^2$, sharp at $P(C_1^*) = 0$ | `case_n1_ineq`, `muellerCubic_C1Star`, `eq_C1Star_of_muellerCubic_eq_zero`, `C1Star_bounds`, `case_n1_sharp`, `case_n1_eight` | Exact. Quantifies over all `x y : Fin 2 → ℝ` with `∀ i, 0 ≤ x i` and `∀ j, 0 ≤ y j`. Sharpness witness has `0 < defect x ∧ 0 < defect y` (non-vacuous). |
| Theorem 2: $4 F(x) F(y) \le F_{\mathrm{cyc}}(x * y)$ for all $m \ge 1$, sharp as $a \to 1^-$; non-cyclic $(1, m)$ bound for all $m \ge 0$ | `cyclic_binom_ineq`, `cyclic_binom_sharp`, `noncyclic_one_m_ineq` | Exact. Sharpness holds for every even `2 * k` (`k ≥ 1`) with `0 < defect ![1, a] ∧ 0 < defect y`. Non-cyclic corollary holds for all `m : ℕ` and `y : Fin (m + 1) → ℝ`. |
| Theorem 3: $\limsup_{n\to\infty} C_n^* \le 1$ | `asymptotic_upper_bound_eventually` | Exact. States `∀ C > 1, ∃ N, ∀ n ≥ N, ∃ x : Fin (n+1) → ℝ, (∀ i, 0 ≤ x i) ∧ 0 < defect x ∧ defect (conv x x) < C * (defect x)^2`. |
| Theorem 4: $\exists C_2 > 0, \forall x, y \in \mathbb{R}_{\ge 0}^3, C_2 F(x) F(y) \le F(x * y)$ | `case_n2_exists` | Exact. Domain is all `Fin 3 → ℝ` with pointwise nonnegativity; `0 < C` explicitly proved. |
| Reduction to unfair $0$–$1$ polynomial conjecture | `unfair_zero_one_of_defect_ineq` | Exact for monic equal-degree nonnegative factors (general unequal-degree follows by zero-padding, not separately stated). |

---

## 6. Known Limitations & Disclosures

1. **General-$n$ Question 1 remains open**: MO 512339 Q1 implies the open unfair $0$–$1$ polynomial conjecture and is not proved here.
2. **Non-constructive constant in `case_n2_exists`**: Theorem 4 proves existence of $C_2 > 0$ via compactness (`IsCompact.exists_isMinOn`) without computing an explicit rational lower bound.
3. **Independent audit disclosure**: Subagent `Algebraist (Targets A and C)` hit individual quota exhaustion earlier in the session. The final Lean proof repair, statement-correspondence check, and literature novelty check were therefore performed sequentially by the primary agent, backed by Lean 4's independent kernel verification and web searches on December 22, 2026.
4. **Trust-base boundary**: Kernel acceptance proves the formal theorems under `[propext, Classical.choice, Quot.sound]`; it does not mechanically verify novelty or open-problem status.
5. **Minor linter hints**: Unused-tactic and unused-simp-arg hints remain in `CaseN1.lean` and `CaseN2.lean` (plus Mathlib's `module` hint), none of which affect proofs or axioms.

---

## 7. ProofGen Monorepo Integration (Lean `v4.36.0`)

- **Integrated location**: `ProofGen/MO512339/{Defs,UnfairReduction,AsymptoticUpperBound,CaseN1,CaseBinomial,CaseN2,Main}.lean` (namespace `ProofGen.MO512339`), imported in `ProofGen.lean`, with docs and audit script in `findings/mo512339/`.
- **Build command**: `export PATH="$HOME/.elan/bin:$PATH" && lake build ProofGen.MO512339.Main` → **exit code `0`** (`Build completed successfully (18263 jobs).`, 0 errors, 0 `sorry`; Mathlib standard-set style linter hints only).
- **Axiom audit**: `export PATH="$HOME/.elan/bin:$PATH" && lake env lean findings/mo512339/audit.lean` → **exit code `0`**; all 35 principal theorems in `ProofGen.MO512339.*` depend exclusively on `[propext, Classical.choice, Quot.sound]`.
- **Placeholder audit**: `rg -n "(sorry|admit|oops|axiom |unsafe |believe_me|native_decide|implemented_by|@\[extern|set_option.*check)" ProofGen/MO512339/` → **0 matches**.
- **CI regression check**: `node findings/run_checks.js` → **exit code `0`** (`10 passed, 0 failed`).

