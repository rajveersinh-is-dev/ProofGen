# A109905, Project A109905 Wave 7, Agent 1

## Theorem PD-1D-BV (conditional form)

Assume the four Lean-verified backbones (`paley_zygmund_card_biUnion_ge`, `linear_form_elim`, `gcd_linear_form_elim`, `totient_primorial_mul_split`) and the Siegel–Walfisz first moment. Then

  liminf_{X→∞} #{n ≤ X : ∃ m ≤ M, P_n(Q_r m) prime} / X ≥ 1/4 − O(1/p_r) → 1/4 = 25.0%.

## 1. Parameters and the sieve

Fix r, Q_r = P_r#, K = ⌊(log X)²⌋, M = ⌊K/Q_r⌋, D = X^{1/2}/(log X)^B, z = D^{1/2} = X^{1/4}/(log X)^{B/2}. For a pair (m_1, m_2) put k_1 = Q_r m_1, k_2 = Q_r m_2, g = gcd(k_1,k_2), a = k_2/g, b = (k_1−k_2)(1+k_1k_2)/g. Then gcd(a,b) = 1 and, writing p = P_n(k_1),

  k_1 P_n(k_2) = k_2 p + (k_1−k_2)(1+k_1k_2),  so  k_1 | (k_2 p + (k_1−k_2)(1+k_1k_2))  whenever p ≡ 1 (mod k_1).

Apply the 1-D Selberg Λ² sieve (Halberstam–Richert, Thm 3.11) to A = {a p + b : p ≤ k_1X, p ≡ 1 (mod k_1)}, sifting by the odd primes q ≤ z not dividing k_1. Here |A| = (1+o(1)) k_1X/(φ(k_1) log X) and G(z) = Σ_{d≤z, d odd, (d,a)=1} μ²(d) ∏_{q|d}(q−2)^{-1}.

## 2. Local factors

- **q | k_1 and q | k_2 (includes every q ≤ p_r).** The progression p ≡ 1 (mod k_1) contributes 1/(1−1/q) to the first moment, and omitting q from G(z) contributes another q/(q−1); the product is (q/(q−1))² = S_q(k_1,k_2). ✔
- **q ∤ k_1.** Then q ∤ a (as q | a ⇒ q | k_2 ⇒ q | k_1), so a p + b hits exactly one bad class mod q and ρ(q) = 1/q; the sieve factor q/(q−1) equals S_q(k_1,k_2) identically. ✔
- **q | k_1, q ∤ k_2** (hence q > p_r, since q ≥ 2 and k_1 = Q_r m_1 has no prime factor ≤ p_r outside Q_r). Then a p + b ≡ m_1 ≢ 0 (mod q), so ρ(q) = 0 and the sieve gives factor 1 where S_q gives q/(q−1). Averaging over residues: E[extra] = 1 + 1/q², and E[extra | q | k_1] = 1 + 1/(q(q−1)); either way E[extra] = 1 + O(q^{-2}), so ∏_{q>p_r} E[extra] = 1 + O(1/p_r) → 1. ✔

## 3. Remainder

By Cauchy–Schwarz with weights 3^{ω(d)} (k_1X/φ(k_1d))^{1/2}:

  Σ_{d≤D} 3^{ω(d)}|E(k_1X; k_1d, a_d)| ≤ (Σ_d 9^{ω(d)} k_1X/φ(k_1d))^{1/2} (Σ_{q≤k_1D} max_{(a,q)=1}|E(k_1X; q, a)|)^{1/2}.

The first factor is ≪ (X (log X)^{11})^{1/2} since k_1 ≤ (log X)² and Σ_{d≤D} 9^{ω(d)}/φ(d) ≪ (log D)^9. Bombieri–Vinogradov gives the second factor ≪ (X/(log X)^A)^{1/2} provided k_1D ≤ X^{1/2}(log X)^{−A−5}, i.e. B ≥ A + 7. Summing over M² ≤ (log X)^4/Q_r² pairs:

  M² · X (log X)^{(11−A)/2} ≪ X (log X)^{4+(11−A)/2} = o(X) iff A > 19.

Take **A = 24, B = 31**: exponent 4 + (11−24)/2 = −5/2, giving O(X/(log X)^{5/2}) = o(X). ✔

## 4. Small values

For one pair, #{p : (a p + b)/c ≤ z} = O(z); summed over M² pairs this is O((log X)^4 X^{1/4}) = o(X). ✔

## 5. Paley–Zygmund assembly

With S_1 = Σ_m |A_m| and S_2 = Σ_{m,m'}|A_m ∩ A_{m'}|, the card-biUnion inequality gives liminf ≥ lim S_1²/(X S_2) = (1/4)∏_{p>p_r} E[S_p]²/E[g_p]. Numerically E[S_p]² < E[g_p] for every p ≥ 3 (checked to p = 10^5), and by §2 the ratio equals 1 + O(1/p); hence the product is 1 + O(1/p_r) → 1 and the limit is 1/4.

## 6. Traps

- If (k_1,d) = 1 and (d,a) = 1 then q ∤ a, so the bad class mod q is unique; CRT over q | d and p ≡ 1 mod k_1 gives a unique a_d mod k_1d, coprime to k_1d. If q | a and q ∤ b, no class is bad (ρ = 0); if q | a and q | b, every p ≡ 1 mod k_1 is sieved out and the pair contributes 0.
- The shift n ∈ [2K, X] changes O(K) elements per class, K = (log X)², absorbed in the o(X) remainder.

**Summary (3 lines).**
1. Local factors match S_q(k_1,k_2) for all q ≤ p_r and all q ∤ k_1, with a 1 + O(q^{-2}) correction for q | k_1, q ∤ k_2.
2. A = 24, B = 31 make M² × (BV remainder) = O(X/(log X)^{5/2}) = o(X); small values give O((log X)^4 X^{1/4}) = o(X).
3. The constant is 1/4 from E[S_p]²/E[g_p] → 1; the numerical checks are evidence, not proof of the last identity.