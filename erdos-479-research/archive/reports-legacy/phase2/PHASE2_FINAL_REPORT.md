# Phase 2 — Bounded Odd-Prime Support Classification, Multi-Prime Bypass & Recurrences

**Git Baseline Commit:** `f729dad` (`Phase 2: Bounded support iff, two-prime barriers, multi-prime bypasses, recurrences, and reviews`)
**Modules:** `BoundedSupport.lean`, `MultiPrime.lean`, `Recurrences.lean`

---

## 1. Executive Summary

Phase 2 completely classified when `A(k)` can contain infinitely many solutions with at most one odd prime divisor (`ω_o(n) ≤ 1`), constructed elementary Aurifeuillean `ω_o(n) = 2` infinite families at `k = 2` and `k = 2^(2^s)`, proved the general **two-prime growth barrier** (`ω_o` unboundedness at the second-largest prime factor) on `K_{remaining}`, formalized exact coprime/squarefree multi-prime adjoining (`n ↦ n * p₁ * p₂`), and audited both Ngai–Lam–Wong's recurrence (`k = -2`) and Alekseyev's shift identity.

---

## 2. Formalized Modules & Verified Results

### 2.1 [`BoundedSupport.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/BoundedSupport.lean) (16 declarations)
- Defines `oddPrimeSupport n` (`n.primeFactors.filter (· ≠ 2)`) and `omegaO n = (oddPrimeSupport n).card`.
- **Complete One-Odd-Prime Classification (`A_le_one_infinite_iff`):**
  `(A k ∩ { n | omegaO n ≤ 1 }).Infinite ↔ k = 0 ∨ k = -1 ∨ ∃ a : ℕ, k = (2 : ℤ) ^ (2 ^ a)`.
  - Proves `mem_A_neg_one_omegaO_le_one_iff` (solutions at `k = -1` with `ω_o(n) ≤ 1` are precisely `3^m`) and `two_pow_two_pow_mul_prime_mem_A` (`2^a * p ∈ A (2^(2^a))` for every odd prime `p`).
- **Track A2 Families:**
  - `A_neg_one_omegaO_eq_infinite`: for every `r ≥ 1`, `(A (-1) ∩ { n | omegaO n = r }).Infinite` via `3^m * ∏_{j=2}^r p_j` with `orderOf (2 : ZMod p_j) = 2 * 3^j` (Bang's theorem).
  - `A_two_omegaO_eq_two_infinite`: elementary Aurifeuillean family `2^(2l) + 1 = L * R` (`l ≥ 7` prime) proved via `exists_aurifeuillean_primes_gt` without Bang or Dirichlet.
  - `A_two_pow_mul_odd_prime_pow_omegaO_eq_two`: extends two-prime families to `k = 2^(2^s * p^e)`.
- **Track A3 — Finite-Support-Plus-One-Prime-Power & Two-Prime-Growth Barriers:**
  - `finite_mem_A_of_primeFactors_sdiff_card_le_one`: for `k ∉ {0, -1} ∪ {2^i : i ≥ 0}` and any finite prime set `S`, `{ n ∈ A k | (n.primeFactors \ S).card ≤ 1 }.Finite`.
  - `two_primes_gt_of_infinite_subset_A`: for `k ∉ {0, -1} ∪ {2^i : i ≥ 1}`, any infinite subset `T ⊆ A k` contains elements whose second-largest prime factor exceeds any bound `B`.

### 2.2 [`MultiPrime.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/MultiPrime.lean) (4 declarations)
- `adjoin_coprime_iff`: for `n ∈ A k`, `0 < Q`, and `Nat.Coprime n Q`,
  `n * Q ∈ A k ↔ k^Q ≡ k [ZMOD n] ∧ (Q : ℤ) ∣ 2^(n * Q) - k`.
- `adjoin_squarefree_finset_iff`: exact squarefree multi-prime extension `n * ∏_{p ∈ P} p ∈ A k ↔ k^Q ≡ k [ZMOD n] ∧ ∀ p ∈ P, (p : ℤ) ∣ 2^(n * (Q / p)) - k`.
- `bypass_ten_witness` & `bypass_twelve_witness`: kernel-verified concrete witnesses proving that multi-prime adjoining strictly escapes single-prime dead ends (e.g., `4 * 23 * 1823 ∈ A 12` whereas `4 * p ∉ A 12` for all primes `p ∤ 4`).

### 2.3 [`Recurrences.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Recurrences.lean) (2 declarations)
- `ngai_lam_wong_step`: formalizes the coupled invariant at `k = -2`: `n ↦ 2^n + 2` preserves `Even n ∧ n ∈ A (-2) ∧ ((n - 1 : ℕ) : ℤ) ∣ 2^n + 1`.
- `alekseyev_map_mem_A`: boundary-exact formulation of Max Alekseyev's shift: for `n ∈ A c`, `1 ≤ c`, and `(2 ≤ c ∨ r = 0)`, `2^r * (2^n - 1) ∈ A (2^(2^r * (c - 1).toNat))`, showing its output target is always a power of `2` (never entering `K_{remaining}`).

---

## 3. Outcome

Phase 2 proved that one-prime adjoining and `ω_o ≤ 1` constructions cannot solve any `k ∈ K_{remaining}`, establishing multi-prime adjoining (`MultiPrime.lean`) as the minimal viable extension mechanism while leaving `K_{remaining}` open.
