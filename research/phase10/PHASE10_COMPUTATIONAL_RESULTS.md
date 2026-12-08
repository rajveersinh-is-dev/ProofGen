# Phase 10 — Computational Results & Counterexample Discovery

All computational results below are reproducible via [`phase10_probes.py`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/computational/phase10_probes.py) and logged in [`phase10_probe_results.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/computational/phase10_probe_results.json).

## 1. Execution & Parameters

- **Command:** `python research/phase10/computational/phase10_probes.py --p-max 89 --p-max-cycle 300 --out research/phase10/computational/phase10_probe_results.json`
- **Runtime:** `65.95s` (`2026-12-08T05:08:25Z`), Exit code `0`.
- **Algorithms:** Sieve of Eratosthenes for odd primes; trial division up to `100,000` + deterministic Miller–Rabin + Pollard-rho (for composites up to `55` digits) to factor `4^p - k`; Baby-Step Giant-Step for discrete logarithms `a_p = log_4(k) mod d_p`; direct modular exponentiation for graph edges `p ∣ 4^q - k` and membership `n ∈ A(k)`.
- **Factorization completeness:** `incomplete_factorizations = 0` for all tested `p ≤ 89` across `k ∈ {6, -6, 10, 12, 14}`.

---

## 2. Residue-Class Distribution of Prime Factors `q ∣ 4^p - k` (`p ≤ 89`)

| `k` | `|P_k|` (`p ≤ 89`) | Odd prime factors `q` tested | Hits (`q ≡ a_p mod d_p`) | Incomplete factorizations | Notable Hits (`q > p`) |
|---:|---:|---:|---:|---:|---|
| `6` | 7 | 22 | 0 | 0 | None for `p ≤ 89` (smallest known: `(211, 15667)`) |
| `-6` | 5 | 17 | 2 | 0 | `(5, 103)` → `1030 ∈ A(-6)`; **`(83, 60298757)` → `10009593662 ∈ A(-6)`** |
| `10` | 5 | 19 | 1 | 0 | `(13, 641)` → `16666 ∈ A(10)` |
| `12` | 5 | 11 | 0 | 0 | None for `p ≤ 89` (smallest known: `(239, 263)`) |
| `14` | 3 | 7 | 2 | 0 | `(5, 101)` → `1010 ∈ A(14)`; **`(11, 419429)` → `9227438 ∈ A(14)`** |

- **Observation:** Prime factors `q ∣ 4^p - k` scatter across residue classes modulo `d_p = ord_p(4)` with no deterministic concentration on `a_p`.
- **New finite witnesses discovered (not proofs of infinitude):**
  - `k = -6`: `(p, q) = (83, 60298757)` (`d_83 = 41`, `a_83 = 16`, `60298757 ≡ 16 mod 41`), giving `2 · 83 · 60298757 = 10009593662 ∈ A(-6)`.
  - `k = 14`: `(p, q) = (11, 419429)` (`d_11 = 5`, `a_11 = 4`, `419429 ≡ 4 mod 5`), giving `2 · 11 · 419429 = 9227438 ∈ A(14)`.

---

## 3. Reciprocal Cycle & Composite-Partner Counterexamples (`p ≤ 300`, `M ≤ 50,000`)

1. **Directed 3-cycle failure (`k = -6`):**
   - Directed cycle `5 → 103 → 79 → 5` (`5 ∣ 4^{79}+6`, `103 ∣ 4^5+6`, `79 ∣ 4^{103}+6`), yet `n = 2 · 5 · 103 · 79 = 81370 ∉ A(-6)`.
   - Exact failure: at `103` (`d_{103}=51, a_{103}=5`), the rest-product is `79 ≢ 1 (mod 51)`; at `79` (`d_{79}=39, a_{79}=25`), the rest-product is `5 ≢ 1 (mod 39)`.
2. **Naive composite-partner counterexamples:**
   - `k = -6, p = 79, M = 25 = 5^2`: `79 ∣ 4^{25}+6`, `25 ∣ 4^{79}+6`, yet `2 · 79 · 25 = 3950 ∉ A(-6)` (`ord_{25}(4) = 10 ∤ 79 · 24`).
   - `k = 10, p = 71, M = 2307 = 3 · 769`: `71 ∣ 4^{2307}-10`, `2307 ∣ 4^{71}-10`, yet `2 · 71 · 2307 = 327594 ∉ A(10)` (`ord_{769}(4) = 192 ∤ 71 · 2306`).
3. **Additional computational checks reported by OpenCode agents (to be consolidated in `phase10_verify_suite.py`):**
   - `w1_progA_prime_supply_2.md`: composite-only sharp example `k = 2, p = 23, M = 31 · 151 = 4681` → `215326 ∈ A(2)` while no prime `q ∣ 4^{23}-2` satisfies `q ≡ 6 (mod 11)`.
   - `w1_progA_algebraic_nt.md`: `k = 324` algebraic factors `U ± 3`, `U^2 + 9` at `p = 23, 29, 53, 59` have zero prime divisors in `a_p (mod d_p)`.
   - `w1b_progC_reciprocal_net.md`: `k = -8, n = 2 · 3 · 11 · 43 = 2838 ∈ A(-8)` (product compensation without a directed cycle).
   - `w1b_progE_indep_group.md`: `k = 125`, `3, 39, 29991 ∈ A(125)`.
