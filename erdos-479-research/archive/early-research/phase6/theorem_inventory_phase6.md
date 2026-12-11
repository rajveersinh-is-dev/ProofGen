# Erdős Problem 479 — Phase 6 Complete Theorem Inventory (34 New Audited Theorems + 5 Predicates/Inductives; 193 Audited Total)

All 34 new Phase 6 theorems compile cleanly under `lake build` (`6,552` jobs, exit `0`, zero errors, zero `sorry` warnings) and pass `lake env lean erdos-479-research/formal/AxiomAudit.lean` (`193` total audited declarations: `159` Phase 1–5 + `34` Phase 6, depending strictly on `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`).

---

## Module 21: [Phase6LiftingDichotomy.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6LiftingDichotomy.lean) (11 theorems audited)

| # | Lean Symbol | Track | Exact Mathematical Claim |
|---|---|---|---|
| 1 | `lcm_div_gcd_eq` | A1 | `s.lcm (fun i => a i / Nat.gcd (a i) n) = s.lcm a / Nat.gcd (s.lcm a) n` for `n ≠ 0` and `∀ i ∈ s, a i ≠ 0`. |
| 2 | `orderOf_k_mod_prime_of_mem_A` | A1 | For odd prime `p ∣ n ∈ A k`, `orderOf (k : ZMod p) = orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n`. |
| 3 | `orderOf_k_mod_oddPart_eq_outsideOrderIndex` | A1 | **Exact Collapse:** For all `n ∈ A k`, `orderOf (k : ZMod (oddPart n)) = outsideOrderIndex n`. |
| 4 | `oddPart_dvd_k_pow_outsideOrderIndex_sub_one` | A1 | For all `n ∈ A k`, `((oddPart n : ℕ) : ℤ) ∣ k ^ outsideOrderIndex n - 1`. |
| 5 | `finite_mem_A_of_outsideOrderIndex_le` | A1/A4 | For `k ∉ {-1, 0, 1}` and `B : ℕ`, `{n ∈ A k | outsideOrderIndex n ≤ B}.Finite`. |
| 6 | `infinite_A_iff_unbounded_outsideOrderIndex` | A4 | **Dichotomy Elimination:** For `k ∉ {-1, 0, 1}`, `(A k).Infinite ↔ ∀ B : ℕ, ∃ n ∈ A k, B < outsideOrderIndex n` (`wieferichOrderPrimes` redundant). |
| 7 | `orderOf_two_mod_prime_pow` | A1/F | Exact LTE prime-power order: `orderOf (2 : ZMod (p^e)) = orderOf (2 : ZMod p) * p ^ (e - (2^orderOf (2 : ZMod p) - 1).factorization p)` (`p` odd prime, `e ≥ 1`). |
| 8 | `wieferichOrderPrimes_487_mem_and_not_dvd_mem_A_ten` | A3 | Explicit separation witness: `487 ∈ wieferichOrderPrimes 10 ∧ ∀ n ∈ A 10, ¬ 487 ∣ n`. |
| 9 | `single_prime_exponent_le_factorization` | A2 | For `k ∉ {-1, 1}`, odd `q^e ∣ n ∈ A k` (`e ≥ 1`), `¬ (q : ℤ) ∣ k ∧ e ≤ (k ^ orderOf (k : ZMod q) - 1).natAbs.factorization q`. |
| 10 | `odd_prime_not_dvd_mem_A_of_v2_ord_ne` | A1 | Odd-`k` 2-adic order-parity sieve: `k % 2 = 1` and `v₂(ord_p(k)) ≠ v₂(ord_p(2))` imply `∀ n ∈ A k, ¬ p ∣ n`. |
| 11 | `prime_pow_outsideOrderIndex_eq` | A1/B1 | For prime `ℓ`, `a ≥ 1`, `n ∈ A (ℓ^a)`: `outsideOrderIndex n = lcm_{q ∣ oddPart n} ord_q(ℓ) / gcd(lcm, a)`. |

---

## Module 22: [Phase6PrimePowerGap.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6PrimePowerGap.lean) (14 theorems audited)

| # | Lean Symbol | Track | Exact Mathematical Claim |
|---|---|---|---|
| 12 | `gap_iff_abs_two_sub_eq_prime_pow_ge_five` | B1 | `((k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs) ↔ ∃ p e, p.Prime ∧ 5 ≤ p ∧ 1 ≤ e ∧ (2 - k).natAbs = p^e`. |
| 13 | `card_A_gt_one_ge_omega_two_sub` | B3 | For `k ≠ 2`, `∃ S : Finset ℕ, S.card = (2 - k).natAbs.primeFactors.card ∧ ∀ n ∈ S, 1 < n ∧ n ∈ A k`. |
| 14 | `exists_three_gt_one_mem_A_of_omega_ge_three` | B3 | `k = 2 ∨ 3 ≤ ω(|2 - k|) → ∃ n₁ ≠ n₂ ≠ n₃ > 1` in `A k`. |
| 15 | `exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two` | B3 | `(Even k ∨ k % 6 = 5) ∧ 2 ≤ ω(|2 - k|) → ∃ n₁ ≠ n₂ ≠ n₃ > 1` in `A k`. |
| 16 | `odd_prime_pow_mem_A_iff` | B1/B2 | Exact prime-power iff (`p` odd prime, `e ≥ 1`): `p^e ∈ A k ↔ ((p^e : ℕ) : ℤ) ∣ 2^(p^(e-1)) - k`. |
| 17 | `two_prime_add_mul_prime_pow_mem_A` | B2 | Signed composite criterion: `p * q ∈ A (2 + σ * p^r) ↔ (2 : ZMod p)^q = 2 ∧ (2 : ZMod q)^p = 2 + σ * p^r`. |
| 18 | `crt_prime_pair_gap_family_signed_mem_A` | B2 | Signed `(p, q)` CRT AP family `{p, p*q} ⊆ A (2 + σ * p^(e₀ + (q-1)*t))`. |
| 19 | `eighty_five_mem_A_two_sub_five_pow` | B2 | Infinite `k ≡ 1 mod 6` gap family: `m % 16 = 12 → 5, 85 ∈ A (2 - 5^m)`. |
| 20 | `three_hundred_sixty_five_mem_A_two_add_five_pow` | B2 | Infinite `k ≡ 1 mod 6` gap family: `m % 72 = 15 → 5, 365 ∈ A (2 + 5^m)`. |
| 21 | `one_hundred_thirty_three_mem_A_two_sub_seven_pow` | B2 | Infinite `k ≡ 1 mod 6` gap family: `m % 3 = 1 → 7, 133 ∈ A (2 - 7^m)`. |
| 22 | `zmod_pow_m_eq_neg_one_iff_div_gcd_eq_two_helper` | B4 | Helper over `ZMod p` (`p` odd prime): `x^m = -1 ↔ orderOf x / gcd (orderOf x) m = 2`. |
| 23 | `exact_neg_power_transfer_mem_A_iff` | B4 | Exact minus-target transfer (`c ≠ 0, t ∈ A c, m ≥ 1`): `m * t ∈ A (-(c^m)) ↔ (∃ s, t = 2^s) ∧ (2 ∣ m → Even c) ∧ ∀ p odd prime ∣ m, ¬ p ∣ c ∧ orderOf ((2 : ZMod p)^t * c⁻¹) / gcd(..., m) = 2`. |
| 24 | `mod_six_eq_five_pow_three_pow_mem_A` | B4 | `c % 6 = 5 → t ∈ A c → 3^r * t ∈ A (c^(3^r))` for all `r : ℕ`. |
| 25 | `mod_six_eq_five_pow_three_pow_infinite` | B4 | `c % 6 = 5 → (solutionSet c).Infinite → (solutionSet (c^(3^r))).Infinite`. |

---

## Module 23: [Phase6MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6MonomialAndAlignment.lean) (9 theorems audited + 5 definitions/inductives)

| # | Lean Symbol | Track | Exact Mathematical Claim |
|---|---|---|---|
| 26 | `padicVal_two_pow_sub_k_dvd_of_mem_A` | F | For `k ∉ {-1, 1}`, odd prime `p ∣ n ∈ A k`: `e ∣ h ∧ h/e = gcd h n ∧ v_p(n) ≤ v_p(k^e-1) ∧ p^min(v_p(2^h-1)+v_p(n), v_p(k^e-1)) ∣ 2^n - k`. |
| — | `ExcessEdge`, `ExcessChain`, `ExcessChainBound` | C | Definitions of excess edges `v_q(C) + v_q(n) < v_q(ord_p(2))` inside `oddPart n` and chain-height bound `≤ H`. |
| 27 | `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le` | C | **General `d ≥ 0` Finiteness:** For `k ∉ {-1, 0, 1}`, `C ≥ 1`, any `d, H : ℕ`: `{n ∈ A k | ord_{oddPart n}(2) ∣ C * n^d ∧ ExcessChainBound C n H}.Finite`. |
| — | `GoodPrimeStep`, `GoodBlockStep` | F | Single-prime and odd-squarefree-block dynamical extension predicates. |
| 28 | `mem_A_mul_prime_iff` | F | Odd `m ∈ A k`, prime `p ∤ m`: `m * p ∈ A k ↔ GoodPrimeStep k m p`. |
| 29 | `mem_A_mul_of_goodBlockStep` | F | Soundness: `m ∈ A k → GoodBlockStep k m Q → m * Q ∈ A k`. |
| 30 | `infinite_of_goodBlockStep` | F | Seed + universal `GoodBlockStep` yields `(solutionSet k).Infinite`. |
| — | `NAPBare`, `NAPUnbounded`, `RecurrenceAlign` | D | Bare non-AP predicate vs. repaired unbounded-`Q` non-AP (`NAPUnbounded`) and recursive alignment (`RecurrenceAlign`). |
| 31 | `bare_NAP_of_odd_mem_A` | D | **Refutation:** Any odd `Q ∈ A k` (even if `A k` finite) satisfies `NAPBare k`. |
| 32 | `ExpFamAP_implies_NAPUnbounded` | D | `ExpFamAP k → NAPUnbounded k`. |
| 33 | `NAPUnbounded_implies_infinite` | D | `k ≠ 1 → NAPUnbounded k → (solutionSet k).Infinite`. |
| 34 | `RecurrenceAlign_implies_infinite` | D | `k ≠ 1 → RecurrenceAlign k → (solutionSet k).Infinite`. |
