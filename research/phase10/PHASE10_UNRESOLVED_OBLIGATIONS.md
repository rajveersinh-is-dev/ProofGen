# Phase 10 — Unresolved Mathematical Obligations

## 1. Primary Unresolved Obligation

For **every** fixed parameter `k_0 ∈ K_remaining = ℤ \ ({0, -1, 1} ∪ {±2^i : i ≥ 1})`, it remains **open** to prove unconditionally:
1. `(A k_0).Infinite` (equivalently, `∀ B, ∃ n ∈ A k_0, B < outsideOrderIndex n`).
2. `ReciprocalTwoHypothesis k_0` or `ReciprocalFourPrimeSupply k_0` or `ReciprocalCompositeSupply k_0` for a single fixed even `k_0 ∈ K_remaining`.
3. `PSP(k_0, n_j)` (a prime divisor `p_j ∣ 2^{n_j} - k_0` with `p_j ≡ 1 (mod X(n_j))` along an unbounded sequence) for any fixed `k_0 ∈ K_remaining`.

---

## 2. Exact Barriers Confirmed in Phase 10

> **Scope note (added in Phase 13, G0 repair).** The barrier discussions below are
> mathematical *arguments written in prose*, not machine-checked theorems. Only
> statements with Lean declarations (e.g. Lemma U) are kernel-verified. "Confirmed"
> therefore means "argued in the accompanying notes", not "formally proved".

1. **Analytic & Sieve Barriers (`w1b_progA_analytic_nt.md`):** Brun/Selberg, Large Sieve, Pólya–Vinogradov/Burgess/Weil, Bombieri–Vinogradov, and unconditional Chebotarev all fail to control prime factors `q ∣ 4^p - k_0` in a single residue class `a_p (mod d_p)` where `d_p ≥ log_2(p - 1) → ∞`.
2. **Cyclotomic & Aurifeuillean Barrier (`Lemma U`, `admissibleFourPrimes_discreteLog_endpoint_finite`):** On `K_remaining`, `{p ∈ P_k : min(a_p, d_p - a_p) ≤ A}` is finite, eliminating primitive-divisor (`q ≡ ±1 mod d_p`) and fixed-field Chebotarev routes.
3. **Composite-Partner & Network Barriers (`Theorem C`, `squarefree_anchored_network_mem_A_iff`, `w2_deepen_compensation.md`):**
   - Composite partners require `ord_{r^e}(4) ∣ p(M - 1)` for every `r^e ∣ M` (and squarefree dominant-factor `d_r / gcd(d_r, p) ∣ M' - 1`).
   - Directed `r`-cycles (`r ≥ 3`) require neutral rest-products (`M_p ≡ 1 mod ord_p(k)`).
   - Fixed-cofactor product compensation shifts `4^p - k_0` to `4^{Cp} - k_0` in class `C^{-1} a_p (mod d_p)` without removing the growing-modulus divisor problem.
4. **Prime-Power `e > 1` Adjoining:** Unresolved in general (`M = 1, p = 3, e = 2, k = 5 → 9 ∉ A(5)`).
