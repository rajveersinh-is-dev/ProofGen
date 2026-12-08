# Phase 8 — Baseline Audit of Phase 7 Repository State

## 1. Git Branch, Ancestry, and Working Tree State

- **Starting Phase 7 Branch & Commit**: `erdos-479-phase7` at commit `45fddc9` (`Phase 7: Operation Unbounded Lift formalization, gap/transfer theorems, anti-circularity audit, and reports`, parent `cb7f876`).
- **Created Phase 8 Branch**: `erdos-479-phase8` via `git checkout -b erdos-479-phase8`.
- **Lean / Mathlib Toolchain**: `leanprover/lean4:v4.36.0` ([lean-toolchain](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/lean-toolchain)), Mathlib `v4.36.0` ([lakefile.toml](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/lakefile.toml)).
- **Inherited Uncommitted Files (Preserved Untouched)**:
  - `?? ProofGen/Conjecture84Rad4Ecc4Part1.lean`
  - `?? ProofGen/Conjecture84Rad5Ecc6.lean`
  - Zero uncommitted modifications to any Erdős 479 file at branch creation.

---

## 2. Baseline Verification Commands & Results

| Gate | Exact Command | Exit Code | Observed Output |
|---|---|---:|---|
| Full Project Build | `lake build` | `0` | `Build completed successfully (6562 jobs).` Zero errors, zero `sorry` warnings. |
| Axiom & Trust-Base Audit | `lake env lean erdos-479-research/formal/AxiomAudit.lean` | `0` | **`242` audited declarations**, zero `sorryAx`/`ofReduceBool`/`trustCompiler`; only `[propext]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`. |
| Forbidden Marker Scan | `Select-String -Path "ProofGen\Erdos479\*.lean" -Pattern "\b(sorry\|admit\|Admitted\|oops\|cheat\|sorryAx\|axiom\|Axiom\|postulate\|unsafe\|believe_me\|native_decide\|ofReduceBool\|trustCompiler)\b"` | `0` | 1 prose comment match at `SpecialCases.lean:9`; zero code matches. |
| Statement Integrity | `git diff 45fddc9 -- ProofGen/Erdos479/Statement.lean` | `0` | Empty diff (`Erdos479Statement`, `solutionSet`, `A` untouched). |
| OpenCode Models | `opencode models 2>&1 \| Select-String -Pattern "subq\|tinsel"` | `0` | `opencode/subq-savant-1.4-free` and `opencode/tinsel-alpha-free` listed (`opencode v2.4.3`). |

---

## 3. Audited Phase 1–7 Definitions, Theorems, and Obstructions

### 3.1 Target Conjecture & Known Infinite Domain
- [Statement.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Statement.lean):
  - `solutionSet (k : ℤ) : Set ℕ := { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }`
  - `A (k : ℤ) : Set ℕ := { n : ℕ | 0 < n ∧ (n : ℤ) ∣ (2 : ℤ) ^ n - k }`
  - `Erdos479Statement : Prop := ∀ᵉ (k : ℤ) (k ≠ 1), (solutionSet k).Infinite`
  - `solutionSet_eq_A {k : ℤ} (hk : k ≠ 1) : solutionSet k = A k`
  - `mem_A_one_iff {n : ℕ} : n ∈ A 1 ↔ n = 1`
- [Main.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Main.lean):
  - `erdos_479_known_infinite`: proves `(solutionSet k).Infinite` for $k \in \{0, -1\} \cup \{2^i : i \ge 1\} \cup \{-2^i : i \ge 1\}$.
  - Remaining domain:
    $$K_{\mathrm{remaining}} = \mathbb{Z} \setminus \bigl(\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\}\bigr).$$

### 3.2 Outside-Order-Index Framework ([OrderLiftingAndShift.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/OrderLiftingAndShift.lean), [Phase6LiftingDichotomy.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6LiftingDichotomy.lean), [Phase7UnboundedLiftAndTrackE.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean))
- `oddPrimeOrderLcm (n : ℕ) : ℕ := (oddPrimeSupport n).lcm (fun p => orderOf (2 : ZMod p))`
- `outsideOrderIndex (n : ℕ) : ℕ := oddPrimeOrderLcm n / Nat.gcd (oddPrimeOrderLcm n) n`
- `orderOf_k_mod_oddPart_eq_outsideOrderIndex {k : ℤ} {n : ℕ} (hn : n ∈ A k) : orderOf (k : ZMod (oddPart n)) = outsideOrderIndex n`
- `oddPart_dvd_k_pow_outsideOrderIndex_sub_one {k : ℤ} {n : ℕ} (hn : n ∈ A k) : ((oddPart n : ℕ) : ℤ) ∣ k ^ outsideOrderIndex n - 1`
- `finite_mem_A_of_outsideOrderIndex_le {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (B : ℕ) : { n : ℕ | n ∈ A k ∧ outsideOrderIndex n ≤ B }.Finite`
- `infinite_A_iff_unbounded_outsideOrderIndex {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) : (A k).Infinite ↔ ∀ B : ℕ, ∃ n ∈ A k, B < outsideOrderIndex n`
- `orderOf_k_dvd_outsideOrderIndex {k : ℤ} {n p : ℕ} (hn : n ∈ A k) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) : orderOf (k : ZMod p) ∣ outsideOrderIndex n`

### 3.3 Prime-Power Gap & Power Transfers ([Phase7PrimePowerGap.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7PrimePowerGap.lean))
- `gap_coprime_six_mem_A`: `k % 6 = 1 ∨ k % 6 = 3 → n ∈ A k → Nat.Coprime n 6`.
- `gap_four_way_classification`: exact 4-case disjoint classification of `((k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs)`.
- `three_sols_two_sub_five_pow_mod_144` & `three_sols_two_add_five_pow_mod_592`: 3-witness progressions across varying $k$ (`5, 85, 185` and `5, 85, 745`), not fixed-$k$ infinitude.
- `mod_six_eq_five_pow_quad_chain_mem_A`, `mod_six_eq_five_pow_quad_chain_infinite`, `mod_six_eq_five_pow_three_mul_seven_infinite`: for `c % 6 = 5` and odd $m \ge 1$ where every prime $q \mid m$ ($q \neq 3$) satisfies $q \nmid c$, $(q-1)/2 \mid m$, and $((2c) : \mathrm{ZMod}\; q)^{(q-1)/2} = 1$, `(solutionSet c).Infinite → (solutionSet (c^m)).Infinite`.
- `even_order_power_transfer_mem_A` & `even_order_power_transfer_infinite`: for `Even c`, $c \neq 0$, $m \ge 1$, if every odd prime $p \mid m$ satisfies $p \nmid c$, $\mathrm{ord}_p(2) \mid m$, and $\mathrm{ord}_p(c) \mid m$, then `(solutionSet c).Infinite → (solutionSet (c^m)).Infinite`.
- `finite_neg_power_transfer_domain`: for all $c \neq 0, m \ge 1$, `{t : ℕ | t ∈ A c ∧ m * t ∈ A (-(c ^ m))}.Finite` (all elements bounded by `c.natAbs`). Directly blocks $t \mapsto m t$ as a negative-target transfer route.

### 3.4 Higher-Order Chains & Anti-Circularity ([Phase7MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7MonomialAndAlignment.lean))
- `excessEdge_lt_and_dvd_outsideOrderIndex`, `excessChain_pairwise_lt`, `excessChain_length_bound_of_mem_A`, `excessChainBound_outsideOrderIndex_of_mem_A`: every `ExcessChain` inside $n \in A(k)$ is strictly increasing with `3 ^ (l.length - 1) ≤ outsideOrderIndex n` and `l.length ≤ (outsideOrderIndex n).primeFactors.card + 1`.
- `odd_k_NAPUnbounded_iff_infinite`: `NAPUnbounded k ↔ (solutionSet k).Infinite` for ALL odd $k$ (including $k=1$).
- `odd_gt_one_exists_lt_aligned`: even $0 < s < Q$ holds automatically for odd $Q > 1$ in $A(k)$ via $s := Q \bmod \mathrm{ord}_Q(2)$.
- `mem_A_neg_two_of_odd_eq_one`, `not_NAPUnbounded_neg_two`, `not_ExpFamSeq_neg_two`: refutes necessity of `NAPUnbounded` and `ExpFamSeq`.

### 3.5 Independent Quadratic & Carmichael Results ([Phase7UnboundedLiftAndTrackE.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean))
- `legendre_two_mul_k_eq_one_of_odd_dvd_mem_A`: for odd $k$, odd prime $p \mid n \in A(k)$ implies `((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1`.
- `legendre_two_mul_k_eq_one_of_reciprocal_pair`: for any $k \in \mathbb{Z}$ and odd primes $p, q$ with $q \mid 2^p - k$ and $p \mid 2^q - k$, both $p$ and $q$ satisfy `((2 * k : ℤ) : ZMod r) ^ ((r - 1) / 2) = 1`.
- `carmichael_alignment_mem_A`: odd $n \mid 2^s - k$ with $\mathrm{ord}_{p^e}(2) \mid |n - s|$ for all odd $p^e \mid n$ satisfies $n \in A(k)$.
- `finite_carmichael_alignment_s_one`: fixed $s = 1$ yields finitely many $n$ when $k \neq 2$.

