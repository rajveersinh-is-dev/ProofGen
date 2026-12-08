# Phase 9 Computational Reconnaissance & Verification Results

All scripts and output artifacts reside in [`research/phase9/computational/`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase9/computational).

---

## 1. Reciprocal-Pair Searches (`reciprocal_pair_search.py`)

### 1.1 Anchored-at-2 Even Candidates (`2 * p * q ∈ A(k)`)
- **Up to `p, q ≤ 5,000`** ([`reciprocal_pair_results.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase9/computational/reciprocal_pair_results.json), 32 even candidates):
  Found anchored-at-2 pairs across 20 parameters, including:
  - `k = -6`: `(5, 103)` -> `1030` (`ord_5(4)=2`, `ord_103(4)=51`)
  - `k = 10`: `(13, 641)` -> `16666` (`ord_13(4)=6`, `ord_641(4)=32`)
  - `k = -10`: `(7, 1171)` -> `16394` (`ord_7(4)=3`, `ord_1171(4)=585`)
  - `k = 12`: `(239, 263)` -> `125714` (`ord_239(4)=119`, `ord_263(4)=131`)
  - `k = 14`: `(5, 101)`, `k = -14`: `(3, 13)`, `k = 18`: `(137, 191)`
  - `k = 26`: 3 pairs (first `(23, 59)`), `k = -26`: 2 pairs (first `(3, 5)`), `k = -30`: 2 pairs (first `(23, 79)`).
  - Note: `k = 6` had `0` pairs up to `5,000` (despite `230` subgroup primes!).
- **Up to `p, q ≤ 30,000`** ([`reciprocal_pair_deep_30k.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase9/computational/reciprocal_pair_deep_30k.json), 3,244 odd primes, `3.65s`):
  - **Discovered for `k = 6`:** `(211, 15667)` -> `n = 6,611,474 ∈ A(6)` (`ord_211(4)=105`, `ord_15667(4)=7833`, `p=211 ≡ e_q`, `q=15667 ≡ 22 (mod 105)`).
  - **Discovered 3 total pairs for `k = 12`:** `(179, 5039)` -> `1,803,962`; `(239, 263)` -> `125,714`; `(1259, 14387)` -> `36,226,466`.
  - **Discovered for `k = -26`:** 3rd pair `(17207, 29033)` -> `999,141,662`.
  - **Discovered for `k = -54`:** `(7, 8219)` -> `115,066` (first example here with `ord_k(q) = 587 < ord_4(q) = 4109`, ratio `7 = p`, confirming `reciprocal_two_larger_prime_orderOf_k_eq`!).
- **Up to `p, q ≤ 100,000`** ([`fast_deep_search.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase9/computational/fast_deep_search.json)):
  - Added 2nd pair for `k = -12`: `(61, 56509)` alongside `(523, 8893)`, and 4th pair for `k = 26`: `(337, 38803)`. Still only `1` pair found up to `100k` for `k = 6`, `-6`, `10`, `-10`, `18`, `-54`.

### 1.2 Odd-Gap Reciprocal Pairs (`p * q ∈ A(k)`)
- **Up to `p, q ≤ 60,000`** ([`gap_search_60k.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase9/computational/gap_search_60k.json), `6.42s`) and **`200,000`** (`fast_deep_search.json`):
  - **`k = 9`**: two new reciprocal pairs discovered at `200k`: `(17, 131063)` -> `2,228,071 ∈ A(9)` and `(239, 70663)` -> `16,888,457 ∈ A(9)` (`A(9) ∩ [1, 500000] = {7}`).
  - **`k = 27`**: discovered `(11213, 15601)` -> `174,934,013 ∈ A(27)` (`A(27) ∩ [1, 500000] = {5}`).
  - **`k = -29`**: discovered `(47, 31963)` -> `1,502,261 ∈ A(-29)` (`A(-29) ∩ [1, 500000] = {31}`).
  - **Still `0` pairs up to `200k`**: `k ∈ {3, -11, 33, -39, 73}`.

---

## 2. Independent Automated Verification (`phase9_verify_suite.py`)

Executed `python research/phase9/computational/phase9_verify_suite.py` (output saved to [`phase9_verify_suite.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase9/computational/phase9_verify_suite.json)) -> **Exit 0, PASS** across `155,122` assertions:
- `discrete_log_iff_checks`: `129,556`
- `reciprocal_pair_theorem_checks`: `72`
- `admissible_four_primes_checks`: `375`
- `neg_two_pow_pair_impossibility_checks`: `23,112`
- `odd_two_pow_odd_order_checks`: `2`
- `witness_verifications`: `11`
- `k_neg_six_refutation`: `1`
- `cofactor_order_pinning_checks`: `1,989`
- `alekseyev_and_quartic_checks`: `4`
