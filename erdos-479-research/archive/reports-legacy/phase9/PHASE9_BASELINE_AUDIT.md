# Phase 9 — Baseline Audit of Phase 8 Repository State

## 1. Baseline Git State & Verification Suite (Pre-Edit)

- **Baseline Branch & Commit**: Branched `erdos-479-phase9` from `erdos-479-phase8` at commit `f5b3ecb38e1e365a5bc0a18f33b33e00becd067f` (`Phase 8: sharp transfer graph, seed obstructions, and Operation First Infinite Seed (Erdos 479)`).
- **Working-Tree Status Before Phase 9 Edits**:
  - Untracked files preserved untouched (not staged in Phase 9):
    - `ProofGen/Conjecture84Rad4Ecc4Part1.lean`
    - `ProofGen/Conjecture84Rad5Ecc6.lean`
  - Zero uncommitted modifications to any Erdős 479 file.
- **Lean / Mathlib Toolchain**: `leanprover/lean4:v4.36.0` ([lean-toolchain](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/lean-toolchain)), Mathlib `v4.36.0` ([lakefile.toml](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/lakefile.toml)).

### Pre-Edit Machine Verification Results

| Gate | Exact Command | Exit Code | Observed Output |
|---|---|---:|---|
| Full Lean Build | `lake build` | `0` | `Build completed successfully (6568 jobs).` Zero errors, zero `sorry` warnings. |
| Axiom & Trust-Base Audit | `lake env lean erdos-479-research/formal/AxiomAudit.lean` | `0` | `EXIT=0 LINES=408 NON_STD=0` (`296` audited declarations, strictly `[propext]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`). |
| Forbidden-Marker Scan | `Select-String -Path "ProofGen\Erdos479\*.lean","ProofGen.lean","erdos-479-research\formal\AxiomAudit.lean" -Pattern ...` | `0` | `0` code matches; only `2` existing documentation comments (`SpecialCases.lean:9`, `ProofGen.lean:69`). |
| Statement Integrity | `git diff 45fddc9 -- ProofGen/Erdos479/Statement.lean` | `0` | Empty diff (`0` lines). |
| Phase 8 Computational Suite | `python research/phase8/computational/phase8_verify_suite.py` | `0` | `ALL PHASE 8 VERIFICATION CHECKS PASSED` across all `13` suites. |
| OpenCode Availability Probe | `opencode run --standalone --auto -m <model> "Reply with OK and nothing else."` | `1` (both) | `opencode/subq-savant-1.4-free` (`3.36s`) and `opencode/tinsel-alpha-free` (`2.91s`) both returned `Error: Free usage limit reached. Connect a provider or subscribe to OpenCode Go to keep going, or switch models.` |

---

## 2. Exact Source-Verified Theorem Statements & Locations

### 2.1 Core Problem Statement ([Statement.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Statement.lean))
- `solutionSet (k : ℤ) : Set ℕ := { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }` (L30–L31)
- `A (k : ℤ) : Set ℕ := { n : ℕ | 0 < n ∧ (n : ℤ) ∣ (2 : ℤ) ^ n - k }` (L34–L35)
- `Erdos479Statement : Prop := ∀ᵉ (k : ℤ) (k ≠ 1), (solutionSet k).Infinite` (L42–L43)
- `Erdos479Canonical : Prop := ∀ k : ℤ, k ≠ 1 → (solutionSet k).Infinite` (L46–L47)
- `solutionSet_eq_A {k : ℤ} (hk : k ≠ 1) : solutionSet k = A k` (L61)
- `mem_A_one_iff {n : ℕ} : n ∈ A 1 ↔ n = 1` (L76)

### 2.2 Known Infinite Families & Barriers ([Main.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Main.lean))
- `erdos_479_known_infinite` (L163–L171): Unconditional proof that `(solutionSet k).Infinite` for $k \in \{0, -1\} \cup \{2^i : i \ge 1\} \cup \{-2^i : i \ge 1\}$.
- Remaining unresolved domain: $K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$.
- `erdos_479_non_trivial` (L174): Unconditional `∃ n > 1, n ∈ A k` for all `k ≠ 1`.
- `erdos_479_finite_support_barrier` (L180): Finite prime-support sets in `A k` are finite for `k ∉ {-1, 0, 1}`.
- `erdos_479_fixed_cofactor_barrier` (L187): Fixed cofactor `M` yields only finitely many primes `p ∤ M` with `M * p ∈ A k` when `∀ i, k ≠ 2^i`.
- `erdos_479_bounded_one_odd_prime_iff` (L194) and `erdos_479_two_prime_growth_barrier` (L201).

### 2.3 Phase 8 Reciprocal Reduction, Orders & Obstructions ([Phase8SeedAndObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase8SeedAndObstructions.lean))
1. **`even_mem_A_two`** (L345–L359, **unconditional**): `Even k → 2 ∈ A k ∧ outsideOrderIndex 2 = 1`.
2. **`anchored_reciprocal_two_implies_infinite`** (L364–L412, **conditional reduction**):
   - Hypotheses: `(hk_even : Even k)`, `(_hk0 : k ≠ 0)` (actually unused in proof body; `hk_even` alone gives `k ≠ 1`), and
     `hrec : ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 < p ∧ 2 < q ∧ (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - k ∧ (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - k`.
   - Conclusion: `(solutionSet k).Infinite`.
   - Verified proof mechanism:
     - `2 ∣ 2^(2pq) - k` since `2pq ≥ 1` and `Even k`;
     - `p ∣ 2^(2pq) - k` via `(2 : ZMod p)^(2q) = k` and Fermat's Little Theorem `ZMod.pow_card` (`a^p = a`);
     - `q ∣ 2^(2pq) - k` symmetrically via `(2 : ZMod q)^(2p) = k` and `ZMod.pow_card`;
     - Pairwise coprimality (`Nat.Coprime 2 p`, `Nat.Coprime 2 q`, `Nat.Coprime p q`, hence `Nat.Coprime 2 (p * q)`) gives `2 * p * q ∈ A k`;
     - Unboundedness: `B < p ≤ p * q ≤ 2 * p * q` gives `B < 2 * p * q`, closing `Set.infinite_of_forall_exists_gt`.
3. **`reciprocal_smaller_prime_orderOf_eq`** (L541–L560, **unconditional**): For odd prime `p`, prime `q > p`, `(p : ℤ) ∣ 2^q - k → orderOf (k : ZMod p) = orderOf (2 : ZMod p)`.
4. **`legendre_two_mul_k_eq_one_of_orderOf_eq`** (L565–L624, **unconditional**): Odd prime `p ∤ k` and `orderOf (k : ZMod p) = orderOf (2 : ZMod p) → ((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1`.
5. **`odd_exp_dvd_prime_iff_orderOf_quot_odd`** (L630–L816, **unconditional**): For odd prime `p ∤ k`, `(∃ q, Odd q ∧ (p : ℤ) ∣ 2^q - k) ↔ orderOf (k : ZMod p) ∣ orderOf (2 : ZMod p) ∧ Odd (orderOf (2 : ZMod p) / orderOf (k : ZMod p))`.
6. **`even_mem_A_legendre_k_eq_one`** (L821–L840, **unconditional**): `2 ∣ n → n ∈ A k → p.Prime → p ≠ 2 → p ∣ n → ((k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1`.
7. **`finite_carmichael_alignment_fixed_s`** (L845–L851, **unconditional**): `k ≠ 2^s → {n | Odd n ∧ (n : ℤ) ∣ 2^s - k}.Finite`.
8. **`exists_aligned_s_iff_mem_A`** (L854–L863, **unconditional**): For `Odd n`, `(∃ s, (n : ℤ) ∣ 2^s - k ∧ ∀ p e, p.Prime → p ≠ 2 → 1 ≤ e → p^e ∣ n → orderOf (2 : ZMod (p^e)) ∣ Int.natAbs ((n : ℤ) - s)) ↔ n ∈ A k`.
9. **`padic_teichmuller_prime_pow_cap`** (L871–L897, **unconditional**): For odd prime `p`, `1 ≤ e`, `p^e ∣ n`, `(p^e : ℤ) ∣ 2^n - k → (p^e : ℤ) ∣ k^(p - 1) - 1`.
10. **`preseed_cofactor_orderOf_k_dvd_outsideOrderIndex`** (L90–L202) and **`finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`** (L208–L273, **unconditional**): For `k ∉ {-1, 0, 1}` and `∀ i, k ≠ 2^i`, only finitely many `M * p^e ∈ A k` (`p ∤ 2M`, `e ≥ 1`) have `outsideOrderIndex M ≤ B`.
11. **`dead_end_prime_adjoin_examples`** (L433–L534) and **`gap_twenty_one_second_witness`** (L902–L956): Concrete verified witnesses/counterexamples.

### 2.4 Phase 8 Transfer Graph ([Phase8TransferGraph.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase8TransferGraph.lean))
1. **`odd_order_power_transfer_mem_A`** (L76–L101) & **`odd_order_power_transfer_infinite`** (L106–L131): Conditional transfer (`(solutionSet c).Infinite → (solutionSet (c^m)).Infinite`) for odd `c`, odd `m ≥ 1`, requiring `¬ (q : ℤ) ∣ c`, `orderOf (4 : ZMod q) ∣ m`, and `orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m` for all prime `q ∣ m`.
2. **`neg_ninety_one_pow_657_infinite`** (L660–L700) & **`fifty_three_pow_5414031_infinite`** (L705–L774): Concrete conditional transfers (`hinf : (solutionSet (-91)).Infinite` and `hinf : (solutionSet 53).Infinite` remain open hypotheses).
3. **`odd_order_power_transfer_forces_mod_six_eq_five`** (L221–L280), **`odd_universal_transfer_obstruction`** (L285–L359), **`three_base_no_nontrivial_power_transfer`** (L363–L421): Unconditional scope obstructions ruling out `c ≡ 1, 3 (mod 6)` universal multiplicative transfers and `m ∈ A(3^m)` for `m > 1`.
4. **`even_universal_power_transfer_iff`** (L428–L479), **`even_order_power_transfer_forces_even_m`** (L483–L520), **`even_order_power_transfer_mul_closed`** (L524–L543): Exact universal transfer characterization for even `c ≠ 0`, showing `m > 1` forces `Even m` and `0 < c^m`, and composition closure under `m₁ * m₂`.
5. **`gap_prime_power_transfer_iff`** (L548–L596): For odd prime `ℓ ∣ 2 - k`, `r ≥ 1`, `t ∈ A k`, `ℓ^r * t ∈ A (k^(ℓ^r)) ↔ orderOf (2 : ZMod ℓ) ∣ t - 1` (witness-dependent, not unconditional infinitude).

---

## 3. Unconditional vs. Conditional Summary & Dependency Chain

- **Unconditional**: All Phase 1–8 structural barriers, finite-support / fixed-cofactor / bounded-index finiteness theorems, order/Legendre necessary criteria, `p`-adic Teichmüller caps, transfer saturation/obstruction theorems, and `erdos_479_known_infinite` on `{0, -1} ∪ {±2^i : i ≥ 1}`.
- **Conditional**: Every infinitude theorem for $k_0 \in K_{\mathrm{remaining}}$ is conditional on either a seed infinitude hypothesis (`hinf : (solutionSet c).Infinite`) or an unproved prime-supply hypothesis (`hrec` in `anchored_reciprocal_two_implies_infinite`, `TrackFPairHypothesis k` in `TrackFAnalyticDynamics.lean`, `NAPUnbounded k`, `RecurrenceAlign`).
- **Dependency Chain (Even Reciprocal Route)**:
  `Unbounded reciprocal pairs ∀ B, R_k(B)` → (`anchored_reciprocal_two_implies_infinite`, using `2 ∈ A k`, `ZMod.pow_card`, pairwise coprimality of `2, p, q`, and `B < 2pq`) → `(solutionSet k).Infinite` → (`even_order_power_transfer_infinite`) → `(solutionSet (k^m)).Infinite` for all compatible even `m`.

---

## 4. Exact Unresolved Mathematical Obligations & Non-Repeatable Approaches

- **Primary Obligation**: Establish $(A(k_0)).\mathrm{Infinite}$ for at least one fixed $k_0 \in K_{\mathrm{remaining}}$ (or construct $\forall B, R_{k_0}(B)$ for an even $k_0 \in K_{\mathrm{remaining}}$).
- **Previously Attempted Approaches Not to Repeat Unmodified**:
  1. Single-step prime adjoining $n \mapsto np$ (`dead_end_prime_adjoin_examples`, `outsideOrderIndex_mul_prime_eq_lcm`).
  2. Non-solution pre-seed cofactor repair $M p^e \in A(k)$ with bounded $X(M)$ (`finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`).
  3. $p$-adic / LTE prime-power chains (`padic_teichmuller_prime_pow_cap`).
  4. Covering congruences on the exponent $n$ (covers only existential prime divisor, not all prime factors of $n$).
  5. Fixed-$s$ or existential Carmichael alignment (`finite_carmichael_alignment_fixed_s`, `exists_aligned_s_iff_mem_A`).
  6. Universal multiplicative transfer $t \mapsto mt$ into $c \equiv 1, 3 \pmod 6$ or negative targets $-(c^m)$ (`odd_universal_transfer_obstruction`, `finite_neg_power_transfer_domain`).
  7. Legendre symbol $\left(\frac{2k}{p}\right) = +1$ alone or one-way divisibility (`reciprocal_pair_probe.py` counterexamples).

---

## 5. Candidate Fixed Parameters

| Candidate $k_0$ | $K_{\mathrm{remaining}}$? | Mathematical Reasons for Selection |
|---|---|---|
| **$18 = 2 \cdot 3^2$** | Yes | Even; $2k = 36 = 6^2$ is a square (automatically passes $(2k/p)=+1$ for all $p > 3$); $18 \equiv 2 \cdot 3^2$ allows $4^q - 18 = 2(2^{2q-1} - 9)$ algebraic study; 17 witnesses $\le 500\text{k}$; strong even transfer reachability. |
| **$-26 = -2 \cdot 13$** | Yes | Even; highest witness count $\le 500\text{k}$ ($24$); small-prime valuation bursts ($3^3 \mid (-26)-1$); even transfer reachability. |
| **$-54 = -2 \cdot 3^3$** | Yes | Even; highest Phase 8 odd reciprocal-pair count $\le 3000$ ($7$ pairs); $3 \nmid n$ for all $n \in A(-54)$; even transfer reachability. |
| **$6, -6, 10, -10, 12, -12, 14, -14$** | Yes | Minimal small-magnitude even parameters in $K_{\mathrm{remaining}}$ with clean factorizations ($2 \cdot 3, 2 \cdot 5, 2^2 \cdot 3, 2 \cdot 7$) and known witnesses ($16666 \in A(10)$, $167716 \in A(12)$). |
| **$53, -7, 5, 3, 21$** | Yes | Odd comparison targets: $53 \equiv 5 \pmod 6$ has `fifty_three_pow_5414031_infinite`; $21$ has `3175999 ∈ A(21)`; $3$ is the isolated minimal odd parameter. |
