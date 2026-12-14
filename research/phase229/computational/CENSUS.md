# Phase 229 — PPow census: is P+(4^p − k) > p for p ≤ 5000?

Evidence only (computational census, not a proof). `PPowHyp219 k` (Phase219AbcReplace.lean:122-124) is the *eventual* statement `∃ B, ∀ admissible p ≥ B, ∃ prime q > p with q ∣ 4^p − k`; a failure at small p does not refute it (cf. k=32 below vs the proved `±2^i` family).

- Bounds: k ∈ [-90, 90], odd primes p ≤ 5000.
- Exact set: Lean `admissibleFourPrimes k` (Phase9PrimePairConstruction.lean:40-41: prime, >2, p∤k, `orderOf (k : ZMod p) = orderOf (4 : ZMod p)`).
- Approximate set: odd primes p ∤ k (task wording).
- Decision: strip all prime factors ≤ p from |4^p−k| (block gcd + q-adic stripping); P+ > p iff remainder > 1. No full factorisation of ~3000-digit numbers is needed; for failures stripping is the complete factorisation, so the reported P+ is exact. N=0 (k=64,p=3) and N=1 are recorded as failures with P+ = 0.
- Validation: brute-order checks 352; sympy.factorint cross-checks 1551 (exact p≤31 + approx p≤19), mismatches 0.

## Headline

- Exact admissible: 157/181 k values pass at every tested p; 24 k values have a failure; total failures 26; largest failing p 7; failures with p>50: 0; with p>100: 0.
- Approximate (p∤k): 150/181 k values pass at every tested p; 31 k values have a failure; total failures 34; largest failing p 7; failures with p>50: 0; with p>100: 0.
- Exact all-pass k: [-90, -89, -88, -87, -86, -85, -84, -83, -82, -81, -79, -78, -77, -76, -75, -74, -73, -72, -71, -70, -69, -68, -67, -66, -65, -64, -63, -62, -61, -60, -59, -58, -57, -55, -54, -53, -52, -51, -50, -49, -48, -47, -46, -45, -43, -42, -41, -40, -39, -38, -37, -36, -35, -34, -33, -31, -30, -29, -28, -27, -26, -25, -24, -23, -22, -21, -20, -19, -18, -16, -15, -14, -13, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 53, 54, 56, 57, 59, 60, 62, 63, 65, 66, 68, 69, 71, 72, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90]
- Exact failing k [k, first_fail_p, P+(there), #fails]: [[-80, 3, 3, 2], [-56, 5, 5, 1], [-44, 3, 3, 1], [-32, 3, 3, 1], [-17, 3, 3, 1], [-8, 3, 3, 1], [10, 3, 3, 1], [16, 3, 3, 1], [24, 5, 5, 1], [28, 3, 3, 1], [37, 3, 3, 1], [40, 3, 3, 1], [46, 3, 3, 1], [52, 3, 3, 1], [55, 3, 3, 1], [58, 3, 3, 1], [61, 3, 3, 1], [64, 3, 0, 2], [67, 3, 3, 1], [70, 3, 3, 1], [73, 3, 3, 1], [76, 3, 3, 1], [82, 3, 3, 1], [88, 3, 3, 1]]
- Approx failing k [k, first_fail_p, P+(there), #fails]: [[-80, 3, 3, 2], [-64, 3, 2, 1], [-56, 5, 5, 1], [-44, 3, 3, 1], [-32, 3, 3, 1], [-17, 3, 3, 1], [-8, 3, 3, 1], [10, 3, 3, 1], [16, 3, 3, 1], [24, 5, 5, 1], [28, 3, 3, 1], [32, 3, 2, 1], [37, 3, 3, 1], [40, 3, 3, 1], [46, 3, 3, 1], [52, 3, 3, 2], [55, 3, 3, 1], [56, 3, 2, 1], [58, 3, 3, 1], [61, 3, 3, 1], [62, 3, 2, 1], [64, 3, 0, 2], [65, 3, 0, 1], [67, 3, 3, 1], [68, 3, 2, 1], [70, 3, 3, 1], [73, 3, 3, 1], [76, 3, 3, 1], [80, 3, 2, 1], [82, 3, 3, 1], [88, 3, 3, 1]]

## Per-k table

| k | known family | exact #p | exact first fail p (P+) | exact #fails | approx #p | approx first fail p (P+) | approx #fails |
|---|---|---|---|---|---|---|---|
| -90 |  | 163 | — | 0 | 666 | — | 0 |
| -89 |  | 157 | — | 0 | 667 | — | 0 |
| -88 |  | 143 | — | 0 | 667 | — | 0 |
| -87 |  | 141 | — | 0 | 666 | — | 0 |
| -86 |  | 124 | — | 0 | 667 | — | 0 |
| -85 |  | 149 | — | 0 | 666 | — | 0 |
| -84 |  | 160 | — | 0 | 666 | — | 0 |
| -83 |  | 141 | — | 0 | 667 | — | 0 |
| -82 |  | 156 | — | 0 | 667 | — | 0 |
| -81 |  | 168 | — | 0 | 667 | — | 0 |
| -80 |  | 150 | 3 (3) | 2 | 667 | 3 (3) | 2 |
| -79 |  | 153 | — | 0 | 667 | — | 0 |
| -78 |  | 149 | — | 0 | 666 | — | 0 |
| -77 |  | 124 | — | 0 | 666 | — | 0 |
| -76 |  | 155 | — | 0 | 667 | — | 0 |
| -75 |  | 106 | — | 0 | 666 | — | 0 |
| -74 |  | 139 | — | 0 | 667 | — | 0 |
| -73 |  | 151 | — | 0 | 667 | — | 0 |
| -72 |  | 125 | — | 0 | 667 | — | 0 |
| -71 |  | 151 | — | 0 | 667 | — | 0 |
| -70 |  | 150 | — | 0 | 666 | — | 0 |
| -69 |  | 152 | — | 0 | 666 | — | 0 |
| -68 |  | 140 | — | 0 | 667 | — | 0 |
| -67 |  | 160 | — | 0 | 667 | — | 0 |
| -66 |  | 129 | — | 0 | 666 | — | 0 |
| -65 |  | 137 | — | 0 | 666 | — | 0 |
| -64 | ±2^i (Phase219 unconditional) | 33 | — | 0 | 668 | 3 (2) | 1 |
| -63 |  | 127 | — | 0 | 666 | — | 0 |
| -62 |  | 161 | — | 0 | 667 | — | 0 |
| -61 |  | 145 | — | 0 | 667 | — | 0 |
| -60 |  | 147 | — | 0 | 666 | — | 0 |
| -59 |  | 138 | — | 0 | 667 | — | 0 |
| -58 |  | 143 | — | 0 | 667 | — | 0 |
| -57 |  | 168 | — | 0 | 666 | — | 0 |
| -56 |  | 145 | 5 (5) | 1 | 667 | 5 (5) | 1 |
| -55 |  | 148 | — | 0 | 666 | — | 0 |
| -54 |  | 179 | — | 0 | 667 | — | 0 |
| -53 |  | 149 | — | 0 | 667 | — | 0 |
| -52 |  | 144 | — | 0 | 667 | — | 0 |
| -51 |  | 150 | — | 0 | 666 | — | 0 |
| -50 |  | 122 | — | 0 | 667 | — | 0 |
| -49 |  | 81 | — | 0 | 667 | — | 0 |
| -48 |  | 110 | — | 0 | 667 | — | 0 |
| -47 |  | 144 | — | 0 | 667 | — | 0 |
| -46 |  | 141 | — | 0 | 667 | — | 0 |
| -45 |  | 144 | — | 0 | 666 | — | 0 |
| -44 |  | 145 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| -43 |  | 158 | — | 0 | 667 | — | 0 |
| -42 |  | 153 | — | 0 | 666 | — | 0 |
| -41 |  | 137 | — | 0 | 667 | — | 0 |
| -40 |  | 149 | — | 0 | 667 | — | 0 |
| -39 |  | 149 | — | 0 | 666 | — | 0 |
| -38 |  | 148 | — | 0 | 667 | — | 0 |
| -37 |  | 140 | — | 0 | 667 | — | 0 |
| -36 |  | 82 | — | 0 | 667 | — | 0 |
| -35 |  | 139 | — | 0 | 666 | — | 0 |
| -34 |  | 147 | — | 0 | 667 | — | 0 |
| -33 |  | 139 | — | 0 | 666 | — | 0 |
| -32 | ±2^i (Phase219 unconditional) | 156 | 3 (3) | 1 | 668 | 3 (3) | 1 |
| -31 |  | 158 | — | 0 | 667 | — | 0 |
| -30 |  | 142 | — | 0 | 666 | — | 0 |
| -29 |  | 156 | — | 0 | 667 | — | 0 |
| -28 |  | 138 | — | 0 | 667 | — | 0 |
| -27 |  | 50 | — | 0 | 667 | — | 0 |
| -26 |  | 134 | — | 0 | 667 | — | 0 |
| -25 |  | 71 | — | 0 | 667 | — | 0 |
| -24 |  | 153 | — | 0 | 667 | — | 0 |
| -23 |  | 142 | — | 0 | 667 | — | 0 |
| -22 |  | 147 | — | 0 | 667 | — | 0 |
| -21 |  | 151 | — | 0 | 666 | — | 0 |
| -20 |  | 142 | — | 0 | 667 | — | 0 |
| -19 |  | 135 | — | 0 | 667 | — | 0 |
| -18 |  | 125 | — | 0 | 667 | — | 0 |
| -17 |  | 148 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| -16 | ±2^i (Phase219 unconditional) | 221 | — | 0 | 668 | — | 0 |
| -15 |  | 144 | — | 0 | 666 | — | 0 |
| -14 |  | 138 | — | 0 | 667 | — | 0 |
| -13 |  | 148 | — | 0 | 667 | — | 0 |
| -12 |  | 103 | — | 0 | 667 | — | 0 |
| -11 |  | 146 | — | 0 | 667 | — | 0 |
| -10 |  | 147 | — | 0 | 667 | — | 0 |
| -9 |  | 48 | — | 0 | 667 | — | 0 |
| -8 | ±2^i (Phase219 unconditional) | 122 | 3 (3) | 1 | 668 | 3 (3) | 1 |
| -7 |  | 136 | — | 0 | 667 | — | 0 |
| -6 |  | 146 | — | 0 | 667 | — | 0 |
| -5 |  | 146 | — | 0 | 667 | — | 0 |
| -4 | ±2^i (Phase219 unconditional) | 56 | — | 0 | 668 | — | 0 |
| -3 |  | 102 | — | 0 | 667 | — | 0 |
| -2 | ±2^i (Phase219 unconditional) | 194 | — | 0 | 668 | — | 0 |
| -1 | ±2^i (Phase219 unconditional) | 1 | — | 0 | 668 | — | 0 |
| 0 | 0 (vacuous: no admissible p) | 0 | — | 0 | 0 | — | 0 |
| 1 | ±2^i (Phase219 unconditional) | 1 | — | 0 | 668 | — | 0 |
| 2 | ±2^i (Phase219 unconditional) | 197 | — | 0 | 668 | — | 0 |
| 3 |  | 161 | — | 0 | 667 | — | 0 |
| 4 | ±2^i (Phase219 unconditional) | 668 | — | 0 | 668 | — | 0 |
| 5 |  | 140 | — | 0 | 667 | — | 0 |
| 6 |  | 153 | — | 0 | 667 | — | 0 |
| 7 |  | 151 | — | 0 | 667 | — | 0 |
| 8 | ±2^i (Phase219 unconditional) | 123 | — | 0 | 668 | — | 0 |
| 9 |  | 302 | — | 0 | 667 | — | 0 |
| 10 |  | 150 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 11 |  | 150 | — | 0 | 667 | — | 0 |
| 12 |  | 161 | — | 0 | 667 | — | 0 |
| 13 |  | 136 | — | 0 | 667 | — | 0 |
| 14 |  | 146 | — | 0 | 667 | — | 0 |
| 15 |  | 147 | — | 0 | 666 | — | 0 |
| 16 | ±2^i (Phase219 unconditional) | 391 | 3 (3) | 1 | 668 | 3 (3) | 1 |
| 17 |  | 130 | — | 0 | 667 | — | 0 |
| 18 |  | 132 | — | 0 | 667 | — | 0 |
| 19 |  | 144 | — | 0 | 667 | — | 0 |
| 20 |  | 128 | — | 0 | 667 | — | 0 |
| 21 |  | 139 | — | 0 | 666 | — | 0 |
| 22 |  | 142 | — | 0 | 667 | — | 0 |
| 23 |  | 146 | — | 0 | 667 | — | 0 |
| 24 |  | 141 | 5 (5) | 1 | 667 | 5 (5) | 1 |
| 25 |  | 304 | — | 0 | 667 | — | 0 |
| 26 |  | 165 | — | 0 | 667 | — | 0 |
| 27 |  | 147 | — | 0 | 667 | — | 0 |
| 28 |  | 154 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 29 |  | 133 | — | 0 | 667 | — | 0 |
| 30 |  | 139 | — | 0 | 666 | — | 0 |
| 31 |  | 139 | — | 0 | 667 | — | 0 |
| 32 | ±2^i (Phase219 unconditional) | 152 | — | 0 | 668 | 3 (2) | 1 |
| 33 |  | 149 | — | 0 | 666 | — | 0 |
| 34 |  | 143 | — | 0 | 667 | — | 0 |
| 35 |  | 148 | — | 0 | 666 | — | 0 |
| 36 |  | 270 | — | 0 | 667 | — | 0 |
| 37 |  | 144 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 38 |  | 143 | — | 0 | 667 | — | 0 |
| 39 |  | 135 | — | 0 | 666 | — | 0 |
| 40 |  | 142 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 41 |  | 146 | — | 0 | 667 | — | 0 |
| 42 |  | 148 | — | 0 | 666 | — | 0 |
| 43 |  | 134 | — | 0 | 667 | — | 0 |
| 44 |  | 148 | — | 0 | 667 | — | 0 |
| 45 |  | 137 | — | 0 | 666 | — | 0 |
| 46 |  | 150 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 47 |  | 142 | — | 0 | 667 | — | 0 |
| 48 |  | 159 | — | 0 | 667 | — | 0 |
| 49 |  | 280 | — | 0 | 667 | — | 0 |
| 50 |  | 135 | — | 0 | 667 | — | 0 |
| 51 |  | 156 | — | 0 | 666 | — | 0 |
| 52 |  | 148 | 3 (3) | 1 | 667 | 3 (3) | 2 |
| 53 |  | 148 | — | 0 | 667 | — | 0 |
| 54 |  | 179 | — | 0 | 667 | — | 0 |
| 55 |  | 134 | 3 (3) | 1 | 666 | 3 (3) | 1 |
| 56 |  | 136 | — | 0 | 667 | 3 (2) | 1 |
| 57 |  | 146 | — | 0 | 666 | — | 0 |
| 58 |  | 150 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 59 |  | 148 | — | 0 | 667 | — | 0 |
| 60 |  | 151 | — | 0 | 666 | — | 0 |
| 61 |  | 141 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 62 |  | 144 | — | 0 | 667 | 3 (2) | 1 |
| 63 |  | 153 | — | 0 | 666 | — | 0 |
| 64 | ±2^i (Phase219 unconditional) | 415 | 3 (0) | 2 | 668 | 3 (0) | 2 |
| 65 |  | 137 | — | 0 | 666 | 3 (0) | 1 |
| 66 |  | 145 | — | 0 | 666 | — | 0 |
| 67 |  | 134 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 68 |  | 150 | — | 0 | 667 | 3 (2) | 1 |
| 69 |  | 145 | — | 0 | 666 | — | 0 |
| 70 |  | 142 | 3 (3) | 1 | 666 | 3 (3) | 1 |
| 71 |  | 151 | — | 0 | 667 | — | 0 |
| 72 |  | 129 | — | 0 | 667 | — | 0 |
| 73 |  | 147 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 74 |  | 152 | — | 0 | 667 | — | 0 |
| 75 |  | 165 | — | 0 | 666 | — | 0 |
| 76 |  | 147 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 77 |  | 158 | — | 0 | 666 | — | 0 |
| 78 |  | 150 | — | 0 | 666 | — | 0 |
| 79 |  | 136 | — | 0 | 667 | — | 0 |
| 80 |  | 139 | — | 0 | 667 | 3 (2) | 1 |
| 81 |  | 258 | — | 0 | 667 | — | 0 |
| 82 |  | 142 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 83 |  | 135 | — | 0 | 667 | — | 0 |
| 84 |  | 144 | — | 0 | 666 | — | 0 |
| 85 |  | 137 | — | 0 | 666 | — | 0 |
| 86 |  | 146 | — | 0 | 667 | — | 0 |
| 87 |  | 135 | — | 0 | 666 | — | 0 |
| 88 |  | 154 | 3 (3) | 1 | 667 | 3 (3) | 1 |
| 89 |  | 131 | — | 0 | 667 | — | 0 |
| 90 |  | 143 | — | 0 | 666 | — | 0 |

## Reading

- Every failure in both sets has p ∈ {3, 5, 7} (exact: 22 at p=3, 3 at p=5, 1 at p=7; approx: 29/4/1). The sole p=7 failure is k=−80: |4^7+80| = 16464 = 2^4·3·7^3. All other failures are immediate from small values: at p=3, |64−k| happens to be {2,3}-smooth (e.g. k=10: 54=2·3^3; k=61: 3; k=64: 0; k=65 approx-only: 1); at p=5, k=−56 (1080), 24 (1000), 64 (960), 52 approx-only (972). For p ≥ 11 there is not one failure in either set up to 5000. This is the expected smooth-number pattern: at tiny p, |4^p−k| is small and can be p-smooth; for larger p a failure would mean an integer of size ≈4^p (smoothness ratio u = log|N|/log p grows from ≈18 at p=50 to ≈800 at p=5000) is p-smooth — heuristically negligible, and none occurs up to 5000.
- Exact vs approximate differ only through the order condition at small p: e.g. k=32 fails approx at p=3 (32=2^5) but p=3 is not exact-admissible for k=32 (ord_3(32)=2 ≠ ord_3(4)=1), and k=−64, 56, 62, 65, 68, 80 are approx-only p=3 failures. The Lean statement quantifies over the exact set, so the exact column is the relevant one; the approx column is a robustness check and gives the same conclusion (no failure p>7).
- Hence the census is consistent with PPowHyp219 holding for every tested k, but it proves it for none of them (beyond the already-known families): 157/181 exact all-pass to 5000 is what smooth-number heuristics predicts for *all* fixed k, and the eventual statement for general k is the Shorey–Tijdeman-type greatest-prime-factor problem for 4^p−k, which is not in Mathlib/repo. The only unconditional families remain k=0 (vacuous) and k=±2^i.

### How the proved ±2^i family works (Phase219)

- Positive case (`PPowHyp219_two_pow`, Phase219AbcReplace.lean:415-443): write 4^p−2^i = 2^i(2^{2p−i}−1) and put m=2p−i. For p ≥ i+4, m ≥ i+8 ≥ 8, so m ≥ 3 and m ≠ 6 (the sole base-2 Bang exception). Base-2 Bang (`exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one`, Phase144Base2Bang.lean:689-696) gives a prime q ∣ 2^m−1 with m ∣ q−1, hence q ≥ m+1 = 2p−i+1 > p, and q ∣ 4^p−2^i. Admissibility is not used.
- Negative case (`PPowHyp219_neg_two_pow`, Phase219AbcReplace.lean:451-492): 4^p+2^i = 2^i(2^m+1) with the same m. Base-2 Bang at exponent 2m gives q with ord_q(2)=2m, so 2m ∣ q−1, q ≥ 2m+1 > p, and (2:ZMod q)^m = −1 (its square is 1; it is not 1, else 2m ∣ m), so q ∣ 2^m+1 ∣ 4^p+2^i.
- Why not base 4 directly: for k=4^a, 4^p−4^a = 4^a(4^{p−a}−1), and a base-4 primitive prime divisor q of 4^{p−a}−1 only satisfies (p−a) ∣ q−1, i.e. q ≥ p−a+1 ≤ p — too weak by a. Passing to base 2 doubles the exponent (2p−2a = 2(p−a) for k=4^a) and repairs the bound: q ≥ 2(p−a)+1 > p eventually. This is exactly why the ±2^i statement (i arbitrary) is the natural closure of the ±4^a cases.

### Why no further Bang-only family is expected (heuristic limitation)

- The Bang inputs available in Phases 139–144 all have the shape: a primitive prime divisor q of b^N−1 (b ≥ 3 in Phase143GeneralBang.lean:656-686; b=2 in Phase144Base2Bang.lean:678-696 with the n=6 exception; b=4 in Phase139AbcBypass.lean:587-593), with N ∣ q−1 hence q ≥ N+1. A proof of PPowHyp219 of this shape needs an identity forcing such a q into 4^p−k for every large admissible p, with N+1 > p, i.e. N linear in p with positive slope.
- For an identity 4^p−k = F·(b^N∓1) with F constant and N = αp−i, comparing exponentials in p forces b^α = 4, i.e. (b,α) ∈ {(2,2), (4,1)}, and then k = ±F with F a power of b — i.e. k = ±2^i (the (4,1) case is the subfamily ±4^a, repaired by (2,2) as above). With an extra p-dependent factor the same comparison forces the p-dependent factor to be constant. In discrete-log terms: for b=2, q ∣ 2^N−1 puts 4^p ≡ k (mod q) inside ⟨2⟩; for large q this cannot be guaranteed for fixed k unless k is itself a power of 2.
- This heuristic rules out only proofs of that exact Bang-factorisation shape. It does not rule out deeper arguments (primitive divisors of Lucas/Lehmer sequences, e.g. for square k via (2^p−t)(2^p+t), or Shorey–Tijdeman-type greatest-prime-factor theorems), but no such input exists in Phases 139–144 or Mathlib, and the census gives no structural clue pointing to one: perfect-power k, square k, and ±2^i members behave in the census exactly like every other k (pass for all p ≥ 11).
- Conclusion (tier B): census table only; no new unconditional family is claimed and no Lean file is added. The census refutes nothing (all failures are at p ≤ 7, below any eventual bound B) and suggests no exceptional k.
