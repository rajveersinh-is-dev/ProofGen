# Phase 2 Independent Mathematical Referee Report — Erdős Problem 479

**Referee:** Independent `research` Subagent (`70b1488d-bf78-4ba2-a104-7187cdb8ec1f`)  
**Final Verdict:** **APPROVED** *(Re-verified after full resolution of initial documentation & attribution objections.)*

---

## 1. Independent First-Principles Reconstruction & Lean Verification

The referee independently reconstructed from first principles and inspected line-by-line all Phase 2 Lean modules (`ProofGen/Erdos479/{BoundedSupport,MultiPrime,Recurrences,Main}.lean`) alongside their Phase 1 dependencies (`Statement`, `PrimeAdjoining`, `LocalObstructions`, `SpecialCases`, `NegTwoPow`, `StructuralTheorems`) and `erdos-479-research/formal/AxiomAudit.lean`:

1. **`mem_A_neg_one_omegaO_le_one_iff` (`BoundedSupport.lean:101–163`):** Reconstructed ($n \in A(-1)$ odd, FLT on $p^b \implies p \mid 3$). Sound.
2. **`A_le_one_infinite_iff` (`BoundedSupport.lean:189–305`):** Verified across all `k : ℤ` (`k = 1, 0, -1, 2^{2^a}, 2^i \neq 2^{2^a}, -2^i`, general `k`). Sound.
3. **`A_neg_one_omegaO_eq_infinite` (`BoundedSupport.lean:311–499`):** Checked edge cases $r = 1$ ($Q = 1$) and $r \ge 2$ (Bang primes with $\operatorname{ord}_{p_j}(2) = 2 \cdot 3^j$, pairwise distinctness with $3$). Sound.
4. **`A_two_omegaO_eq_two_infinite` (`BoundedSupport.lean:537–764`):** Verified elementary Aurifeuillean factorization $2^{2\ell} + 1 = L_\ell R_\ell$ ($\ell \ge 7$ prime), $\gcd(L_\ell, R_\ell) = 1$, $25 \nmid 2^{2\ell} + 1$, exclusion of $r = 3, 5, 15$, and $\operatorname{ord}_p(2) = \operatorname{ord}_q(2) = 4\ell \implies pq \in A(2)$. Sound.
5. **`A_two_pow_mul_odd_prime_pow_omegaO_eq_two` (`BoundedSupport.lean:910–1002`):** Verified via `Nat.exists_prime_gt_modEq_one` for $k = 2^{2^s p^e}$. Sound.
6. **`finite_mem_A_of_primeFactors_sdiff_card_le_one` & `two_primes_gt_of_infinite_subset_A` (`BoundedSupport.lean:770–905`):** Verified uniform bound $M \le M_{\max}(k, S)$, Fermat reduction $q \mid 2^M - k \neq 0$, and $P_2^+(n) \to \infty$ for all $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$. Sound.
7. **`adjoin_coprime_iff`, `adjoin_squarefree_finset_iff`, `bypass_ten_witness`, `bypass_twelve_witness` (`MultiPrime.lean`):** Exact equivalences without $\gcd(k, n) = 1$ and verified strict bypass witnesses. Sound.
8. **`ngai_lam_wong_step` & `alekseyev_map_mem_A` (`Recurrences.lean`):** Verified coupled $k = -2$ recurrence step and boundary-exact Alekseyev shift ($2 \le c \vee r = 0$) over `(ZMod M)ˣ`. Sound.

Running `lake env lean erdos-479-research/formal/AxiomAudit.lean` exited `0`; all 40 audited declarations depend exclusively on `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`.

---

## 2. Initial Objections & Verified Resolutions

1. **OEIS Attribution (`literature_review.md`, `open_questions.md`, `research_log.md`, `final_proof_report.md`):** Initial draft incorrectly contrasted `167716 ∈ A(12)` and `6611474 ∈ A(6)` against `oeis_2n_mod_n.txt`. **Resolved:** verified files now explicitly credit OEIS sequences `A128122`, `A051447`, `A128123`, `A128124` and scope Phase 2's novelty strictly to the formal Lean proofs (`bypass_ten_witness`, `bypass_twelve_witness`).
2. **Two-Prime Support Precision (`two_prime_support.md`):** Fixed $k = -4$ smaller vs larger odd prime (`677` vs `8681`), separated $i = 2^s$ ($\omega_o(i) = 0$) from $\omega_o(i) \ge 2$, and corrected Mertens' asymptotic to $\sum_{p \le X} \frac{\log p}{p} \sim \log X$. **Resolved.**
3. **Conditional Hypothesis $\mathcal{H}_{\text{adjoin}}(k)$ (`independent_constructions.md`, `open_questions.md`):** Removed the falsified universal single-prime clause and restricted $\mathcal{H}_{\text{adjoin}}(k)$ to nontrivial coprime multipliers $Q > 1$ (`adjoin_coprime_iff`). **Resolved.**

---

## 3. Final Certification

- **Mathematical Soundness & Integrity:** Zero unproved hypotheses, zero circular reliance on Erdős 479, accurate `PARTIAL RESULTS` classification.
- **Final Verdict:** **APPROVED**.
