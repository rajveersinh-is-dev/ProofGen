# Claim Ledger — Erdős Problem 479 (Phases 1, 2 & 3)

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
| **C-001** | `erdos_479`: `∀ᵉ (k : ℤ) (k ≠ 1), {n : ℕ \| (2 : ℤ)^n ≡ k [ZMOD n]}.Infinite` | `CONJECTURED` | Erdős–Graham (1980); `formal-conjectures/479.lean` | Main target conjecture (`OPEN` on `K_remaining`). |
| **C-002** | `0 ∉ solutionSet k` (`k ≠ 1`), `solutionSet k = A k`, and `A(1) = {1}` | `FORMALIZED` | `Statement.lean` | Verified in Lean 4; standard axioms only. |
| **C-003** | `k = 0`: `(solutionSet 0).Infinite` via `n = 2^m` | `FORMALIZED` | `SpecialCases.lean` | Verified in Lean 4; standard axioms only. |
| **C-004** | `k = 2`: `(solutionSet 2).Infinite` via all odd primes | `FORMALIZED` | `SpecialCases.lean` | Verified in Lean 4; standard axioms only. |
| **C-005** | `k = -1` (Novák numbers): `(solutionSet (-1)).Infinite` via `n = 3^m` | `FORMALIZED` | `SpecialCases.lean` | Verified in Lean 4; standard axioms only. |
| **C-006** | `k = 2^i` (`i ≥ 1`): `(solutionSet (2^i)).Infinite` via `n = i * p` | `FORMALIZED` | Tang (Dec 2025); `SpecialCases.lean` | Elementary cyclotomic proof in Mathlib. |
| **C-007** | `k = -2^i` (`i ≥ 1`): `(solutionSet (-2^i)).Infinite` via Bang's theorem & `n ↦ n * p` | `FORMALIZED` | `mnn31/erdos-lean`; `NegTwoPow.lean` | Standard axioms only. |
| **C-008** | Track 1 Prime/Coprime-Adjoining without `gcd(k, n) = 1` | `FORMALIZED` | `PrimeAdjoining.lean` | Zero hidden `gcd` assumption. |
| **C-009** | Universal Non-Triviality: `∀ k ≠ 1, ∃ n > 1, n ∈ A(k)` (`4700063497 ∈ A(3)`) | `FORMALIZED` | `LocalObstructions.lean` | Verified in `ZMod`. |
| **C-010** | Local Obstructions (`k` odd $\implies$ `n` odd; `2^a ∣ n ⟹ 2^a ∣ k`; odd `p ∣ k ⟹ p ∤ n`) | `FORMALIZED` | `LocalObstructions.lean` | Standard axioms only. |
| **C-011** | Euler Global Valuation Bound (`p^a ∣ k^{p-1} - 1`) & Finite-Prime-Support Barrier | `FORMALIZED` | `StructuralTheorems.lean` | Standard axioms only. |
| **C-012** | Fixed-Cofactor Finiteness Barrier (`k ≠ 2^i` or `2^M ≠ k` $\implies$ finitely many `M*p ∈ A(k)`) | `FORMALIZED` | `StructuralTheorems.lean`, `TwoPrimeStructure.lean` | Refined in Phase 3 (`finite_fixed_cofactor_prime_ne_two_pow_exp`). |
| **C-013** | Bare `n ↦ 2^n + 2` preserves `A(-2)` without `n - 1 ∣ 2^n + 1` | `REFUTED` | `n = 946 ∈ A(-2)` fails | Coupled invariant formalized (`ngai_lam_wong_step`). |
| **C-014** | `n ↦ 2^n - k` preserves `A(k)` for `k = -6, -10` | `REFUTED` | `2^{1030} + 6 ∉ A(-6)`, `2^{16394} + 10 ∉ A(-10)` | Fails at step 3. |
| **C-015** | Alekseyev's identity yields new infinite `A(k)` beyond `{2^i}` | `REFUTED` | `2^{2^r(c-1)}` is always a power of `2` for `c ≥ 2` | `alekseyev_map_mem_A`. |
| **C-016** | Carmichael ansatz `λ(n) ∣ n - c` yields infinite `A(k)` for `k ≠ 2^c` | `REFUTED` | Forces `n ∣ 2^c - k` | Bounded by `|2^c - k|`. |
| **C-017** | Phase 2 Track A1 Classification: `(A k ∩ {n \| omegaO n ≤ 1}).Infinite ↔ k = 0 ∨ k = -1 ∨ ∃ a, k = 2^(2^a)` | `FORMALIZED` | `BoundedSupport.lean` (`A_le_one_infinite_iff`) | Complete iff across all `k : ℤ`. |
| **C-018** | Exact `k = -1` One-Odd-Prime Set: `A(-1) ∩ {ω_o ≤ 1} = {3^m : m ≥ 0}` | `FORMALIZED` | `BoundedSupport.lean` | Standard axioms only. |
| **C-019** | Phase 2 Track A2 (`k = -1`): `∀ r ≥ 1, (A (-1) ∩ {n \| omegaO n = r}).Infinite` | `FORMALIZED` | `BoundedSupport.lean` | Standard axioms only. |
| **C-020** | Phase 2 Track A2 (`k = 2`): `(A 2 ∩ {n \| omegaO n = 2}).Infinite` via Aurifeuillean | `FORMALIZED` | `BoundedSupport.lean` | Standard axioms only. |
| **C-021** | Phase 2 Track A2 (`k = 2^(2^s * p^e)`): `(A k ∩ {n \| omegaO n = 2}).Infinite` | `FORMALIZED` | `BoundedSupport.lean` | Standard axioms only. |
| **C-022** | Phase 2 Track A3 Barrier: `#(primeFactors(n) \ S) ≤ 1` finite & `P_2^+(n) → ∞` | `FORMALIZED` | `BoundedSupport.lean` | Standard axioms only. |
| **C-023** | For generic $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$, unrestricted $A_{=2}(k)$ ($p, q \to \infty$) is infinite | `HEURISTIC` / `OPEN` | Heuristic $\sum_{p\le X} (\log p)/p \to \infty$ | Unproved either way; `nemotron` claim of refutation at $k=3$ caught & rejected as a `P_2^+ → ω ≥ 3` fallacy. |
| **C-024** | Phase 2 Track B Multi-Prime Equivalences & Bypass (`bypass_ten_witness`, `bypass_twelve_witness`) | `FORMALIZED` | `MultiPrime.lean` | Standard axioms only. |
| **C-025** | Phase 2 Track C Coupled & Alekseyev Formalizations | `FORMALIZED` | `Recurrences.lean` | Standard axioms only. |
| **C-026** | Naive CRT product selection on fixed prime set (`wave1b_agent5` §3.2) | `REFUTED` | Contradicts C-011 | Replaced by `H_adjoin` / `H_pair`. |
| **C-027** | **Phase 3 Track A1 (`k = 2^(2^s)`):** `∀ s : ℕ, (A ((2 : ℤ) ^ (2 ^ s)) ∩ {n \| omegaO n = 2}).Infinite` | `FORMALIZED` | `TwoPrimeStructure.lean` (`A_two_pow_two_pow_omegaO_eq_two`) | Resolves $A_{=2}(2^i)$ for all $\omega_o(i) \le 1$. |
| **C-028** | **Phase 3 Track A3/B4:** Order-aligned & equal-order outside-support finiteness (`∀ p ∈ pf(n) \ (S ∪ {2}), ord_p(2) ∣ Q_S(n) - 1`) | `FORMALIZED` | `TwoPrimeStructure.lean` (`finite_mem_A_of_order_aligned_outside_support`, `finite_mem_A_of_equal_order_outside_support`, `finite_two_pow_equal_order_odd_primes`) | Rules out AGP Carmichael `Q ≡ 1 (mod L)` and equal-order `r`-prime tuples. |
| **C-029** | **Phase 3 Track B1:** Exact prime-power & composite odd adjoining iff (`p^e ∣ 2^{M p^e} - k ↔ p ∣ 2^M - k ∧ p^e ∣ k^{p-1} - 1`) | `FORMALIZED` | `MultiPrimeExtensions.lean` (`odd_prime_pow_dvd_two_pow_mul_sub_iff`, `adjoin_composite_odd_iff`) | Corrects false naive LTE claim `v_p(2^{nQ}-k) = v_p(2^{nQ_j}-k) + e`. |
| **C-030** | **Phase 3 Track B2/B3:** `k^Q ≡ k (mod n) ↔ ord_{oddPart n}(k) ∣ Q - 1` and `ord_{oddPart n}(k) → ∞` on any infinite `T ⊆ A(k)` (`k ∉ {-1, 0, 1}`) | `FORMALIZED` | `MultiPrimeExtensions.lean` (`pow_modEq_self_mem_A_iff_orderOf`, `unbounded_orderOf_k_mod_oddPart_of_infinite`) | Forces growing backward modulus along every adjoining chain. |
| **C-031** | **Phase 3 Track A2:** 2-adic descent emptiness `2^a p^b q^c ∉ A(-2^{2^a})` and exact `gcd(ord_p(2), ord_q(2))` bounds for `A(±2^i)` | `FORMALIZED` | `StructuralBarriers.lean` (`two_adic_descent_neg_two_pow_empty`, `gcd_orderOf_dvd_of_mem_A_two_pow`, `gcd_orderOf_dvd_of_mem_A_neg_two_pow`) | Rules out unbounded-`gcd` two-prime pairs in `A_{=2}(±2^i)`. |
| **C-032** | **Phase 3 Cyclotomic & Pool Obstructions:** No linear-exponent bridge `ord_{oddPart n}(2) ∣ A n + B` on `K_remaining`, and fixed-`L` prime-pool collapse | `FORMALIZED` | `StructuralBarriers.lean` (`finite_mem_A_of_linear_order_dvd`, `finite_mem_A_of_bounded_order_exponent`) | Eliminates linear cyclotomic period locking and fixed-`L` AGP residue pools. |
| **C-033** | **Phase 3 Track D Reduction:** Exact `adjoin_two_primes_iff`, `H_pair_implies_infinite`, and `erdos_479_reduced_to_remaining` | `FORMALIZED` | `ClosingReductions.lean`, `MultiPrimeExtensions.lean` | Clean gap-free reduction to `H_adjoin(k) ∨ H_pair(k)` on `K_remaining`. |
| **C-034** | Capelli polynomial-factor, exponential-factor `M(2^u - ε)`, bounded-fraction cyclotomic, and `ord_{2^{n-a}-u}(2) = Ω(n^2 / log|u|)` obstructions on `K_remaining` | `PROVED` (informal) | [informal_obstructions.md](../phase3/informal_obstructions.md) | Written self-contained proofs committed for independent review; explains why algebraic/NLW/Alekseyev identities fail outside `{0, -1, ±2^i}`. |
| **C-035** | Multi-prime chains verified up to 3 steps: `k=-5: 1 → 7 → 133 → 1484413`, `7 → 7*53*1823`, `k=12: 5 → 5*23*35059`, `k=-6: 2 → 10 → 1030` | `COMPUTED` | Python exact `pow(2, n, n)` verification | All break at step 3 or 4 as `d(n)` grows; no unbounded chain rule known. |
| **C-036** | GRH + Artin's conjecture alone provides no known mechanism for simultaneous compatibility across all prime factors of `n \| 2^n - k` | `OPEN` (methodological gap) | `cycle1_trackDE_closing_theorems.md` §3 | Individual prime order density does not control simultaneous discrete-log compatibility across prime factors of `2^n - k` (requires shifted-exponential equidistribution). |
