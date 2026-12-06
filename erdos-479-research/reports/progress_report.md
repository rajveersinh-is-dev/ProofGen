# Progress Report — Autonomous Research on Erdős Problem 479 (Phase 1 & Phase 2)

**Overall Status:** `PARTIAL RESULTS` (Full conjecture remains open for $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$).

## Phase 1 Accomplishments (Cycles 0–3)
1. **Verified Literature & Novelty Audit:** Audited Erdős–Graham (1980), Bloom's `erdosproblems.com/479`, Quanyu Tang's Dec 2025 note (`A_note_on_Erdos_Problem_479.tex`), *Mathematical Excalibur* Vol. 14 No. 2 (2009), `mnn31/erdos-lean`, and OEIS Wiki `oeis_2n_mod_n.txt`.
2. **Complete Lean 4 Formalization of Known Infinite Regimes (`ProofGen.Erdos479`):** `erdos_479_zero`, `erdos_479_two`, `erdos_479_neg_one`, `erdos_479_two_pow` (`Nat.exists_prime_gt_modEq_one`), and `erdos_479_neg_two_pow` (Bang's theorem), unified in `erdos_479_known_infinite`, preserving exact `479.lean` syntax (`Erdos479Statement` + `erdos479Statement_iff`).
3. **Phase 1 Structural & Non-Triviality Theorems:** `exists_gt_one_mem_A` (`4700063497 ∈ A(3)`), `adjoin_prime_of_dvd`, `odd_prime_pow_dvd_k_pow_pred_sub_one`, `finite_mem_A_of_primeFactors_subset`, `finite_fixed_cofactor_prime_of_not_two_pow`.

## Phase 2 Accomplishments (Structural Breakthrough Initiative)
1. **Track A1 Complete One-Odd-Prime Classification (`BoundedSupport.lean`):**
   - Formalized `A_le_one_infinite_iff`: `(A k ∩ { n | omegaO n ≤ 1 }).Infinite ↔ k = 0 ∨ k = -1 ∨ ∃ a, k = 2 ^ (2 ^ a)`, holding across all `k : ℤ` including `k = 1` and non-Fermat powers of $2$ (like $k = 8, 32$), plus exact `mem_A_neg_one_omegaO_le_one_iff` ($A_{\le 1}(-1) = \{3^m : m \ge 0\}$).
2. **Track A2 Families & Open-Case Analysis (`BoundedSupport.lean`, `two_prime_support.md`):**
   - Formalized `A_neg_one_omegaO_eq_infinite` ($\forall r \ge 1$), elementary Aurifeuillean `A_two_omegaO_eq_two_infinite` (via $2^{2\ell} + 1 = L_\ell R_\ell$ and $25 \nmid 4^\ell + 1$ for primes $\ell \ge 7$), and `A_two_pow_mul_odd_prime_pow_omegaO_eq_two` ($k = 2^{2^s p^e}$).
3. **Track A3 Two-Prime-Growth Barrier (`BoundedSupport.lean`):**
   - Formalized `finite_mem_A_of_primeFactors_sdiff_card_le_one` (allowing unbounded prime powers $q^c$ outside $S$) and `two_primes_gt_of_infinite_subset_A` (second-largest prime factor $P_2^+(n) \to \infty$ on every infinite subset of $A(k)$ for all $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$).
4. **Track B Multi-Prime Adjoining & Bypass (`MultiPrime.lean`):**
   - Formalized `adjoin_coprime_iff`, `adjoin_squarefree_finset_iff`, `bypass_ten_witness`, and `bypass_twelve_witness` (proving OEIS witness `4 * 23 * 1823 ∈ A 12` bypasses the dead-end `∀ p ∤ 4, 4 * p ∉ A 12`).
5. **Track C Recurrences (`Recurrences.lean`):**
   - Formalized Ngai–Lam–Wong coupled invariant step `ngai_lam_wong_step` ($k = -2$) and boundary-exact `alekseyev_map_mem_A` (fixing the $c = 1, r \ge 1$ edge case).
6. **Deep Computational Scans (`phase2_scripts/`):**
   - Scanned $N \le 10^7$ in 13.11s (`deep_scan_10m.json`), tested Track A3 across $k \in [-50, 50] \setminus \{1\}$ (0 violations), and independently audited 40 Lean declarations (`lake build` exit `0`, `[propext, Classical.choice, Quot.sound]` only).
