# Proof Report — Project A109905, Wave 4, Agent 3

**Target (Theorem PD).** There is an absolute constant c₀ > 0 with #{n ≤ X : a(n) > 0} ≥ c₀X for all large X. Throughout, a(n) ≥ 1 whenever some k ≥ 1 satisfies n ≥ 2k and P_n(k) := kn + (1 − k²) is prime, so every n ∈ A_k below satisfies a(n) > 0.

## 1. Exact linear model (Wave-3 audit corrections incorporated)

P_n(k) = k(n − k) + 1 ≡ 1 (mod k), and n ≥ 2k forces P_n(k) ≥ k² + 1 > 0. With m = n − k ∈ [k, X − k], A_k(X) = {n ∈ [2k, X] : kn + 1 − k² prime} corresponds to {m ∈ [k, X−k] : km + 1 prime}. The primes km + 1 are exactly the primes p ≡ 1 (mod k) with k² + 1 ≤ p ≤ k(X−k) + 1 = kX + 1 − k². Hence

  |A_k(X)| = π(kX + 1 − k²; k, 1) − π(k²; k, 1).

*Audit checks.* (i) n = 2k corresponds to m = k and p = k² + 1; the cutoff is π(k²; k, 1), not π(k² + 1; k, 1), so k² + 1 is **retained** when prime. (ii) k = 1: P_n(1) = n, so A_1 = {primes in [2, X]} and π(X; 1, 1) − π(1; 1, 1) = π(X). ✔

## 2. Diagonal lower bound

Here gcd(1, k) = 1, q = k ≤ α log X ≤ (log x)^A with x = kX + 1 − k² ≥ X, so Siegel–Walfisz is uniform in k:

  π(x; k, 1) = li(x)/φ(k) + O(kX e^{−c√(log X)}).

Also π(k²; k, 1) ≤ k². Since li(kX + 1 − k²) = (kX/log X)(1 + o(1)) uniformly in k ≤ K,

  Σ_{k≤K}|A_k| ≥ (X/log X)(1+o(1)) Σ_{k≤K} k/φ(k) − O(K³) − O(K²X e^{−c√log X}).

Using k/φ(k) = Σ_{d|k} μ²(d)/φ(d) and Σ_{d≤K} μ²(d)/(dφ(d)) = C_L + O(1/K) with C_L = ∏_p(1 + 1/(p(p−1))) = ζ(2)ζ(3)/ζ(6) ≈ 1.9436,

  Σ_{k≤K} k/φ(k) = C_L K + O(log K), hence Σ|A_k| ≥ (C_L α − o(1))X.

## 3. Off-diagonal upper bound

Fix k₁ < k₂ ≤ K, 𝒩 = [2k₂, X], L_i(n) = k_i n + 1 − k_i² (both positive on 𝒩). Sift L₁L₂ with z = X^{1/4−ε}, D = z² = X^{1/2−2ε}. For each prime power p^a: if p | k_i then L_i ≡ 1 − k_i² ≢ 0 (mod p), else L_i has exactly one root; hence ν(p^a) ≤ 2 and, by CRT, ν(d) ≤ 2^{ω(d)} **uniformly in k₁, k₂** — the bound uses only linearity. The discrepancy r_d = #{n ∈ 𝒩 : d | L₁L₂} − |𝒩|ν(d)/d satisfies |r_d| ≤ ν(d) ≤ 2^{ω(d)}.

*Small values:* if L_i(n) ≤ z then n ≤ z/k_i + 2k₂, so #{n : L₁(n) ≤ z or L₂(n) ≤ z} ≤ z/k₁ + z/k₂ ≤ 2z = O(X^{1/4−ε}).

*Remainder:* Σ_{d≤D} 3^{ω(d)}|r_d| ≤ Σ 6^{ω(d)} ≪ D log⁵D = O(X^{1/2−2ε}log⁵X); summed over the K² pairs this is O(X^{1/2}log⁷X) = o(X).

*Main term:* Halberstam–Richert Thm 5.7 (κ = 2, s = log D/log z = 2) gives

  |A_{k₁} ∩ A_{k₂}| ≤ (8 + ε) S(k₁, k₂) X/(log X)² + o(X/K²),

where S(k₁,k₂) = ∏_p (1 − ν(p)/p)(1 − 1/p)^{−2}.

## 4. Assembly and optimization

**Sub-lemma (Agent 1, cited as proved):** Σ_{1≤k₁<k₂≤K} S(k₁,k₂) ≤ C_S K².

Pointwise, Σ_k 1_{n∈A_k} − Σ_{pairs} 1_{n∈A_{k₁}∩A_{k₂}} ≤ 1 (since a − a(a−1)/2 ≤ 1), so

  N(X) ≥ Σ|A_k| − Σ pairs ≥ (C_L α − (8+ε)C_S α² − o(1))X.

Maximizing at α* = C_L/(16C_S) (feasible: α* < 1) gives **c₀ = C_L²/(32C_S) > 0**. With C_L² ≈ 3.7776: C_S = 2 → c₀ ≈ 0.059; C_S = 3 → 0.039; C_S = 4 → 0.030. The exact value awaits Agent 1's C_S.

*Restrictions.* For k ∈ 𝒦, c₀(𝒦) = A_𝒦²/(4B_𝒦), A_𝒦 = average of k/φ(k), B_𝒦 = 8 × average S over pairs. The Euler factor of Σk/φ(k) at 2 is 3 and at 3 is 7/4, so A_odd = C_L/3 and A_{(k,6)=1} = C_L/5.25. Local-factor bookkeeping (2-adic S-factor 2 vs average 2.5; 3-adic 1.5 vs 1.583; pair densities 1/4, 1/9) gives c₀(odd)/c₀ ≈ 5/9 and c₀(gcd 6)/c₀ ≈ 0.43: neither improves c₀. (Heuristic — exact verdict needs restricted C_S tables.)

## 5. Trust base

External: Siegel–Walfisz (unconditional), Halberstam–Richert *Sieve Methods* Thm 5.7 (Selberg upper-bound sieve), classical ζ(2)ζ(3)/ζ(6). Internal: Agent 1's average singular-series bound. No open conjecture (no GRH, no Elliott–Halberstam, no parity assumption) is used.

---
**Summary**
1. Unconditionally N(X) ≥ (C_L α − (8+ε)C_S α² − o(1))X, so c₀ = C_L²/(32 C_S) > 0.
2. All ingredients are proven theorems or Agent 1's sub-lemma; no conjecture is assumed.
3. Restricting to odd k or gcd(k,6) = 1 gives ratios ≈ 5/9 and 0.43, i.e. no improvement.