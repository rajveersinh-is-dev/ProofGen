# Phase 7 — Baseline Audit of Phase 6 Repository State

## 1. Git Branch, Ancestry, and Working Tree Inspection

- **Starting Phase 6 Branch & Commit**: `erdos-479-phase6` at commit `cb7f8764d32847a1ae05f194ffd9c276c77f1855` (`Phase 6: Operation Lifting Dichotomy formalization, probes, and audit`, parent `7f5b711`).
- **Created Phase 7 Branch**: `erdos-479-phase7` via `git checkout -b erdos-479-phase7` (preserving all uncommitted working-tree files and edits untouched).
- **Lean / Mathlib Toolchain**: `leanprover/lean4:v4.36.0` ([lean-toolchain](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/lean-toolchain)), Mathlib `v4.36.0` ([lakefile.toml](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/lakefile.toml)).
- **Directory Layout Convention**: Existing Erdős 479 research reports and computational scripts reside under `erdos-479-research/research/phase{2..6}/`; Phase 7 deliverables are placed correspondingly under `erdos-479-research/research/phase7/`.

### Uncommitted Working-Tree State Inherited at Branch Creation
Inspecting `git status -s` on `erdos-479-phase6` revealed uncommitted work post-`cb7f876` that was **not** reflected in [PHASE6_FINAL_REPORT.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/reports/PHASE6_FINAL_REPORT.md):
1. `M ProofGen/Erdos479/ReductionAudit.lean` (+320 lines, lines 608–927): adds `mem_A_of_dvd_and_orderAlign`, `ExpFamSeq`, `ExpFamSeqOn`, `ExpFamSeqOn_implies_infinite`, `ExpFamSeq_implies_infinite`, `ExpFamAP_implies_ExpFamSeq`, `ExpFamPoly`, `ExpFamPoly_implies_infinite`, `ExpFamAP_implies_ExpFamPoly`, `orderOf_two_zmod_dvd_of_dvd`, `prime_dvd_k_sub_two_of_prime_aligned`, `prime_dvd_k_sub_two_of_prime_pow_aligned`, `finite_prime_aligned_dvd_k_sub_two`, and `expFamSeq_neg_one_three_pow`.
2. `M ProofGen/Erdos479/TransferAndMultiplicity.lean` (+211 lines, lines 547–757): adds `exists_three_gt_one_mem_A_of_three_le_primeFactors_card`, `prime_sq_mem_A_iff`, `prime_mul_mem_A_iff_of_dvd`, and `prime_pow_gap_iff`.
3. `?? ProofGen/Erdos479/BridgeLiftingTransfer.lean` (256 lines, not imported in `ProofGen.lean`/`Main.lean`): synthesizes Track A × Track B (`pow_orderOf_sub_one_ne_zero`, `factorization_le_of_pow_dvd_mem_A`, `mem_wieferichOrderPrimes_of_pow_two_dvd_of_mem_A`, `prime_sq_mem_A_iff_mem_wieferich_of_sq_dvd_two_sub`, `prime_mem_A_two_add_prime_pow`, `prime_mem_A_two_sub_prime_pow`, etc.).
4. `?? ProofGen/Erdos479/TrackFAnalyticDynamics.lean` (218 lines, not imported in `ProofGen.lean`/`Main.lean`): independent dynamical map `T_k(n) = 2^n - k` and `TrackFPairHypothesis`.
5. `?? erdos-479-research/research/computations/phase6_scripts/trackF_probe.py` & `trackF_probe.json`.
6. `?? ProofGen/Conjecture84Rad4Ecc4Part1.lean` & `ProofGen/Conjecture84Rad5Ecc6.lean` (unrelated Conjecture 84 files; left untouched).

---

## 2. Baseline Verification Commands & Results (Pre-Edit)

| Gate | Exact Command | Observed Result |
|---|---|---|
| Full Project Build | `lake build` | **Exit `1` (FAILED)** — `ProofGen.Erdos479.ReductionAudit` failed at `lines 863:48` (`unsolved goals ⊢ 0 < ?m.93`) and `919:15, 920:8` (`Unknown constant Nat.dvd_sub'`) inside the uncommitted `expFamSeq_neg_one_three_pow`. All Phase 6 committed modules (`Phase6LiftingDichotomy`, `Phase6PrimePowerGap`, `Phase6MonomialAndAlignment`, `TransferAndMultiplicity`) compiled with 0 errors and 0 `sorry`s. |
| Untracked `TrackFAnalyticDynamics` | `lake env lean ProofGen/Erdos479/TrackFAnalyticDynamics.lean` | **Exit `0`** (passes with 5 `haveI` style warnings). |
| Untracked `BridgeLiftingTransfer` | `lake env lean ProofGen/Erdos479/BridgeLiftingTransfer.lean` | **Exit `1`** — blocked solely because `ReductionAudit.olean` did not build. |
| Forbidden Marker Scan | `Select-String -Path "ProofGen\Erdos479\*.lean" -Pattern "\b(sorry\|admit\|Admitted\|oops\|cheat\|sorryAx\|axiom\|Axiom\|postulate\|unsafe\|believe_me\|native_decide\|ofReduceBool\|trustCompiler)\b"` | **Exit `0`** — single prose match at `SpecialCases.lean:9`, zero code markers across all `.lean` files in `ProofGen/Erdos479/`. |
| Target Statement Integrity | `git diff cb7f876 -- ProofGen/Erdos479/Statement.lean` | **Exit `0`**, empty diff (`Statement.lean` untouched). |
| OpenCode Model Listing | `opencode models 2>&1 \| Select-String -Pattern "subq\|tinsel"` | **Exit `0`** — both `opencode/subq-savant-1.4-free` and `opencode/tinsel-alpha-free` are available. |

*(Because `ReductionAudit.olean` failed to build in the inherited dirty working tree, `AxiomAudit.lean` could not be run until either repairing the two tactic lines in `expFamSeq_neg_one_three_pow` or restoring `ReductionAudit.lean`. Per Phase 7 instructions, no Phase 6 work will be discarded; we will audit and repair the two broken tactic lines in `expFamSeq_neg_one_three_pow` during Phase 7 formalization.)*

---

## 3. Verified Target Statement, Solved Cases, and $K_{\mathrm{remaining}}$

### Target Conjecture ([Statement.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Statement.lean))
- `solutionSet (k : ℤ) : Set ℕ := { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }`
- `A (k : ℤ) : Set ℕ := { n : ℕ | 0 < n ∧ (n : ℤ) ∣ (2 : ℤ) ^ n - k }`
- `Erdos479Statement : Prop := ∀ᵉ (k : ℤ) (k ≠ 1), (solutionSet k).Infinite`
- `erdos479Statement_iff : Erdos479Statement ↔ ∀ k : ℤ, k ≠ 1 → (solutionSet k).Infinite`
- `solutionSet_eq_A {k : ℤ} (hk : k ≠ 1) : solutionSet k = A k`
- `mem_A_one_iff {n : ℕ} : n ∈ A 1 ↔ n = 1`

### Previously Solved Cases & Remaining Domain ([Main.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Main.lean), [ClosingReductions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/ClosingReductions.lean))
- `erdos_479_known_infinite` proves `(solutionSet k).Infinite` for:
  `k = 0 ∨ k = -1 ∨ (∃ i : ℕ, 1 ≤ i ∧ k = (2 : ℤ) ^ i) ∨ (∃ i : ℕ, 1 ≤ i ∧ k = -((2 : ℤ) ^ i))`.
- `erdos_479_reduced_to_remaining` reduces `Erdos479Statement` to:
  $$K_{\mathrm{remaining}} = \{k \in \mathbb{Z} \mid k \ne 0 \land k \ne 1 \land k \ne -1 \land (\forall i \ge 1, k \ne 2^i) \land (\forall i \ge 1, k \ne -2^i)\}.$$

---

## 4. Authoritative Definitions & Theorem Signatures Verified in Source

### A. Lifting & Outside-Order-Index Structure ([OrderLiftingAndShift.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/OrderLiftingAndShift.lean), [Phase6LiftingDichotomy.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6LiftingDichotomy.lean))
- `oddPrimeOrderLcm (n : ℕ) : ℕ := (oddPrimeSupport n).lcm (fun p => orderOf (2 : ZMod p))`
- `liftingExcess (n : ℕ) : ℕ := orderOf (2 : ZMod (oddPart n)) / oddPrimeOrderLcm n`
- `outsideOrderIndex (n : ℕ) : ℕ := oddPrimeOrderLcm n / Nat.gcd (oddPrimeOrderLcm n) n`
- `wieferichOrderPrimes (k : ℤ) : Set ℕ := { p : ℕ | p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ k ∧ ((p ^ 2 : ℕ) : ℤ) ∣ k ^ orderOf (k : ZMod p) - 1 }`
- `orderOf_k_mod_oddPart_eq_outsideOrderIndex {k : ℤ} {n : ℕ} (hn : n ∈ A k) : orderOf (k : ZMod (oddPart n)) = outsideOrderIndex n`
- `oddPart_dvd_k_pow_outsideOrderIndex_sub_one {k : ℤ} {n : ℕ} (hn : n ∈ A k) : ((oddPart n : ℕ) : ℤ) ∣ k ^ outsideOrderIndex n - 1`
- `finite_mem_A_of_outsideOrderIndex_le {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (B : ℕ) : { n : ℕ | n ∈ A k ∧ outsideOrderIndex n ≤ B }.Finite`
- `infinite_A_iff_unbounded_outsideOrderIndex {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) : (A k).Infinite ↔ ∀ B : ℕ, ∃ n ∈ A k, B < outsideOrderIndex n`

### B. Prime-Power Gap & Transfers ([Phase6PrimePowerGap.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6PrimePowerGap.lean), [TransferAndMultiplicity.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/TransferAndMultiplicity.lean))
- `gap_iff_abs_two_sub_eq_prime_pow_ge_five (k : ℤ) : ((k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs) ↔ ∃ p e : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 ≤ e ∧ (2 - k).natAbs = p ^ e`
- Uncommitted variant `prime_pow_gap_iff {k : ℤ}` in `TransferAndMultiplicity.lean` states the signed equivalent `k = 2 + (ℓ : ℤ)^e ∨ k = 2 - (ℓ : ℤ)^e` with `ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ 3 ∧ 1 ≤ e`.
- `exists_three_gt_one_mem_A_of_omega_ge_three {k : ℤ} (h : k = 2 ∨ 3 ≤ (2 - k).natAbs.primeFactors.card)`
- `exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two {k : ℤ} (hk_res : Even k ∨ k % 6 = 5) (hcard : 2 ≤ (2 - k).natAbs.primeFactors.card)`
- `odd_prime_pow_mem_A_iff {k : ℤ} {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) : p ^ e ∈ A k ↔ ((p ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ (p ^ (e - 1)) - k`
- `crt_prime_pair_gap_family_signed_mem_A`: for `p ≠ q` primes, `e₀ ≥ 1`, `(2 : ZMod p)^q = 2`, `(σ : ZMod q) * p^e₀ = 2^p - 2`, all `e = e₀ + (q-1)*t` satisfy `p, p*q ∈ A (2 + σ * p^e)`.
- Concrete families: `eighty_five_mem_A_two_sub_five_pow` (`m % 16 = 12`), `three_hundred_sixty_five_mem_A_two_add_five_pow` (`m % 72 = 15`), `one_hundred_thirty_three_mem_A_two_sub_seven_pow` (`m % 3 = 1`).
- `exact_neg_power_transfer_mem_A_iff {c : ℤ} (hc0 : c ≠ 0) {t m : ℕ} (ht : t ∈ A c) (hm : 1 ≤ m)`
- `mod_six_eq_five_pow_three_pow_infinite {c : ℤ} (hc6 : c % 6 = 5) (r : ℕ) (hinf : (solutionSet c).Infinite) : (solutionSet (c ^ (3 ^ r))).Infinite`

### C. Higher-Order Monomial Chains & Alignment ([Phase6MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6MonomialAndAlignment.lean), [ReductionAudit.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/ReductionAudit.lean))
- `ExcessEdge (C n q p : ℕ) : Prop := q ∈ (oddPart n).primeFactors ∧ p ∈ (oddPart n).primeFactors ∧ C.factorization q + n.factorization q < (orderOf (2 : ZMod p)).factorization q`
- `ExcessChain (C n : ℕ) : List ℕ → Prop` (inductive chain of `ExcessEdge`)
- `ExcessChainBound (C n H : ℕ) : Prop := ∀ l : List ℕ, ExcessChain C n l → l.length ≤ H`
- `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le` (for `k ∉ {-1, 0, 1}`, `C ≥ 1`, `d, H : ℕ`)
- `ExpFamAP (k : ℤ) : Prop := ∃ D s₀ : ℕ, 0 < D ∧ ∀ t : ℕ, ∃ Q : ℕ, Odd Q ∧ 2 ^ t < Q ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (s₀ + D * t) - k ∧ ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ Q → Q ≡ s₀ + D * t [MOD orderOf (2 : ZMod (p ^ e))]`
- `NAPUnbounded (k : ℤ) : Prop := ∀ B : ℕ, ∃ s Q : ℕ, Odd Q ∧ B < Q ∧ (Q : ℤ) ∣ (2 : ℤ) ^ s - k ∧ ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ Q → Q ≡ s [MOD orderOf (2 : ZMod (p ^ e))]`
- `RecurrenceAlign (k : ℤ) : Prop` (recursive `Q (t+1) = Q t * q` along `s (t+1) = s t + orderOf (2 : ZMod (Q t))` with `q ≡ 1 [MOD orderOf (2 : ZMod (Q t))]` and `Q t ≡ s (t+1) [MOD orderOf (2 : ZMod q)]`)
- `GoodPrimeStep` / `GoodBlockStep` and `infinite_of_goodBlockStep`

---

## 5. Discrepancies Recorded Between Phase 6 Reports and Source

1. **Dirty Working Tree vs. Committed `cb7f876`**: Phase 6 reports describe commit `cb7f876` (`lake build` exit 0, `193` audited theorems). The actual working tree contains +531 uncommitted lines across `ReductionAudit.lean` and `TransferAndMultiplicity.lean`, plus two untracked Lean modules (`BridgeLiftingTransfer.lean`, `TrackFAnalyticDynamics.lean`), and `ReductionAudit.lean` fails to compile at lines 863 and 919–920 (`expFamSeq_neg_one_three_pow`).
2. **Exact `orderOf_two_mod_prime_pow` Formula vs. Prose**: [PHASE6_LIFTING_DICHOTOMY.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase6/PHASE6_LIFTING_DICHOTOMY.md) line 44 initially writes `e - v_p(...)` and adds a parenthetical self-correction; the authoritative Lean theorem `orderOf_two_mod_prime_pow` uses truncated `Nat` subtraction `e - (2 ^ orderOf (2 : ZMod p) - 1).factorization p` (which evaluates to `0` when `e ≤ β`).
3. **Analytic Density Gloss**: Theorems `exists_three_gt_one_mem_A_of_omega_ge_three` and `exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two` formalize deterministic prime-factor-count conditions; natural density `1` of those sets is an analytic gloss, not a formalized Lean density statement.
4. **Phase 6 Unresolved Obligations Summary** ([PHASE6_UNRESOLVED_OBLIGATIONS.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase6/PHASE6_UNRESOLVED_OBLIGATIONS.md)): Four open bottlenecks remain:
   1) Unconditional construction of unbounded `outsideOrderIndex` inside `A(k)` for $k \in K_{\mathrm{remaining}}$;
   2) Unconditional aligned exponent families (`ExpFamAP`, `ExpFamSeq`, `NAPUnbounded`, `RecurrenceAlign`, `GoodBlockStep`);
   3) Unbounded `ExcessChain` height for monomial regime $d \ge 2$;
   4) Finite-`k` multiplicity in sporadic prime-power gap values (`k = 3, 11, 21, 73, 123, ...`) and general base-power transfer beyond $(c \equiv 5 \pmod 6, 3^r)$.
