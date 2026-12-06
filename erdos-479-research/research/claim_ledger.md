# Claim Ledger — Erdős Problem 479 (Phase 1 & Phase 2)

Status definitions:
- `PROVED`: Complete rigorous argument independently checked by ≥2 reviewers.
- `FORMALIZED`: Lean 4 proof compiles with exit code `0`, zero `sorry`, standard axioms only.
- `KNOWN`: Supported by a verified primary mathematical source.
- `COMPUTED`: Established only within a finite verified computational range.
- `CONJECTURED`: Plausible but unproved.
- `HEURISTIC`: Supported by intuition or experiments only.
- `REFUTED`: Counterexample or logical contradiction established.
- `UNKNOWN`: Not yet sufficiently investigated.

| ID | Statement | Status | Source / Evidence | Reviewer Notes |
|---|---|---|---|---|
| **C-001** | `erdos_479`: `∀ᵉ (k : ℤ) (k ≠ 1), {n : ℕ \| (2 : ℤ)^n ≡ k [ZMOD n]}.Infinite` | `CONJECTURED` | Erdős–Graham (1980); `formal-conjectures/479.lean` | Main target conjecture (`OPEN` outside `{0, -1, ±2^i}`). |
| **C-002** | `0 ∉ solutionSet k` (`k ≠ 1`), `solutionSet k = A k`, and `A(1) = {1}` | `FORMALIZED` | `Statement.lean` (`zero_not_mem_solutionSet`, `solutionSet_eq_A`, `mem_A_one_iff`) | Verified in Lean 4; standard axioms only. |
| **C-003** | `k = 0`: `(solutionSet 0).Infinite` via `n = 2^m` | `FORMALIZED` | `SpecialCases.lean` (`erdos_479_zero`) | Verified in Lean 4; standard axioms only. |
| **C-004** | `k = 2`: `(solutionSet 2).Infinite` via all odd primes | `FORMALIZED` | `SpecialCases.lean` (`erdos_479_two`) | Verified in Lean 4; standard axioms only. |
| **C-005** | `k = -1` (Novák numbers): `(solutionSet (-1)).Infinite` via `n = 3^m` | `FORMALIZED` | `SpecialCases.lean` (`erdos_479_neg_one`) | Verified in Lean 4; standard axioms only. |
| **C-006** | `k = 2^i` (`i ≥ 1`): `(solutionSet (2^i)).Infinite` via `n = i * p` (`exists_prime_gt_modEq_one`) | `FORMALIZED` | Tang (Dec 2025); `SpecialCases.lean` (`erdos_479_two_pow`) | Elementary cyclotomic proof in Mathlib. |
| **C-007** | `k = -2^i` (`i ≥ 1`): `(solutionSet (-2^i)).Infinite` via Bang's theorem & `n ↦ n * p` | `FORMALIZED` | `mnn31/erdos-lean`; `NegTwoPow.lean` (`erdos_479_neg_two_pow`) | Adapted to `ProofGen` Lean 4.36.0; standard axioms only. |
| **C-008** | Track 1 Prime/Coprime-Adjoining without `gcd(k, n) = 1`: `adjoin_prime_of_dvd`, `adjoin_coprime_of_dvd` | `FORMALIZED` | `PrimeAdjoining.lean` | Zero hidden `gcd` assumption. |
| **C-009** | Universal Non-Triviality: `∀ k ≠ 1, ∃ n > 1, n ∈ A(k)` (`4700063497 ∈ A(3)`) | `FORMALIZED` | `LocalObstructions.lean` (`exists_gt_one_mem_A`, `witness_4700063497_mem_A_three`) | `4700063497 = 19 * 47 * 5263229` verified in `ZMod`. |
| **C-010** | Local Obstructions (`k` odd $\implies$ `n` odd; `2^a ∣ n ⟹ 2^a ∣ k`; odd `p ∣ k ⟹ p ∤ n`) | `FORMALIZED` | `LocalObstructions.lean` | Verified in Lean 4; standard axioms only. |
| **C-011** | Euler Global Valuation Bound (`p^a ∣ k^{p-1} - 1`) & Finite-Prime-Support Barrier (`k ∉ {-1, 0, 1}`) | `FORMALIZED` | `StructuralTheorems.lean` | Rules out pure `p^m` towers & finite prime sets. |
| **C-012** | Fixed-Cofactor Finiteness Barrier (`k ≠ 2^i ⟹` finitely many `p ∤ M` with `Mp ∈ A(k)`) | `FORMALIZED` | `StructuralTheorems.lean` | Rules out Tang's `n = M * p` template for `k ≠ 2^i`. |
| **C-013** | Bare `n ↦ 2^n + 2` preserves `A(-2)` without `n - 1 ∣ 2^n + 1` | `REFUTED` | `n = 946 ∈ A(-2)` fails `2^{946} + 2 ∈ A(-2)` | Coupled invariant formalized in Phase 2 (`ngai_lam_wong_step`). |
| **C-014** | `n ↦ 2^n - k` preserves `A(k)` for `k = -6, -10` | `REFUTED` | `2^{1030} + 6 ∉ A(-6)`, `2^{16394} + 10 ∉ A(-10)` | Fails at third iterate. |
| **C-015** | Alekseyev's identity yields new infinite `A(k)` beyond `{2^i}` | `REFUTED` | `2^{2^r(c-1)}` is always a power of `2` for `c ≥ 2` | Boundary-corrected identity formalized (`alekseyev_map_mem_A`). |
| **C-016** | Carmichael ansatz `λ(n) ∣ n - c` yields infinite `A(k)` for `k ≠ 2^c` | `REFUTED` | Forces `n ∣ 2^c - k` | Bounded by `|2^c - k|`. |
| **C-017** | **Phase 2 Track A1 Classification:** `(A k ∩ {n \| omegaO n ≤ 1}).Infinite ↔ k = 0 ∨ k = -1 ∨ ∃ a, k = 2^(2^a)` | `FORMALIZED` | `BoundedSupport.lean` (`A_le_one_infinite_iff`) | Complete iff across all `k : ℤ`, incl. `k=1` and `k=2^i ≠ 2^(2^a)`. |
| **C-018** | Exact `k = -1` One-Odd-Prime Set: `A(-1) ∩ {ω_o ≤ 1} = {3^m : m ≥ 0}` | `FORMALIZED` | `BoundedSupport.lean` (`mem_A_neg_one_omegaO_le_one_iff`) | Unique prime `p = 3`. |
| **C-019** | **Phase 2 Track A2 (`k = -1`):** `∀ r ≥ 1, (A (-1) ∩ {n \| omegaO n = r}).Infinite` | `FORMALIZED` | `BoundedSupport.lean` (`A_neg_one_omegaO_eq_infinite`) | Uses `3^m * ∏_{j=2}^r p_j` (`orderOf 2 = 2*3^j`); refutes naive `ω_o ≤ 2` finiteness. |
| **C-020** | **Phase 2 Track A2 (`k = 2`):** `(A 2 ∩ {n \| omegaO n = 2}).Infinite` via Aurifeuillean `L * R = 2^(2l) + 1` (`l ≥ 7` prime) | `FORMALIZED` | `BoundedSupport.lean` (`A_two_omegaO_eq_two_infinite`) | Elementary proof (`¬ 25 ∣ 2^(2l)+1`); matches Beeger/Rotkiewicz/Schinzel family. |
| **C-021** | **Phase 2 Track A2 (`k = 2^(2^s * p^e)`):** `(A k ∩ {n \| omegaO n = 2}).Infinite` | `FORMALIZED` | `BoundedSupport.lean` (`A_two_pow_mul_odd_prime_pow_omegaO_eq_two`) | Refutes naive `ω_o ≤ 2` finiteness for `k = 8, 32, ...` |
| **C-022** | **Phase 2 Track A3 Barrier:** `k ∉ {0,-1} ∪ {2^i : i ≥ 0}` $\implies$ `{n ∈ A(k) \| #(primeFactors(n) \ S) ≤ 1}` finite, and `P_2^+(n) → ∞` on any infinite `T ⊆ A(k)` | `FORMALIZED` | `BoundedSupport.lean` (`finite_mem_A_of_primeFactors_sdiff_card_le_one`, `two_primes_gt_of_infinite_subset_A`) | Allows arbitrary `q^c` outside `S`; forces second-largest prime factor to grow. |
| **C-023** | For generic $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$, unrestricted $A_{=2}(k)$ ($p, q \to \infty$) is infinite | `HEURISTIC` / `OPEN` | $\sum_{p \le X} (\log p)/p$ diverges; `10M` scan finds 12 hits ($k=-4$), 5 hits ($k=-3$), `6611474 ∈ A(6)`, `2228071 ∈ A(9)` | Unproved in either direction; bounded $\min(p,q)$ is finite by C-022. |
| **C-024** | **Phase 2 Track B Multi-Prime Equivalences & Bypass:** `adjoin_coprime_iff`, `adjoin_squarefree_finset_iff`, `bypass_ten_witness`, `bypass_twelve_witness` | `FORMALIZED` | `MultiPrime.lean` | Proves `4 * 23 * 1823 ∈ A 12` while `∀ p ∤ 4, 4 * p ∉ A 12`. |
| **C-025** | **Phase 2 Track C Coupled & Alekseyev Formalizations:** `ngai_lam_wong_step`, `alekseyev_map_mem_A` | `FORMALIZED` | `Recurrences.lean` | Exposes & fixes `c = 1, r ≥ 1` failure of Alekseyev's shift identity. |
| **C-026** | Naive CRT product selection under discrete-log equidistribution ($H_{479}$ §3.2) builds elements on fixed prime set $\{p_1, \dots, p_m\}$ | `REFUTED` | Adversarial audit of `wave1b_agent5`; contradicts C-011 | Replaced by well-formed $\mathcal{H}_{\text{adjoin}}(k)$ reduction. |
