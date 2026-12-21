# Project A109905 — Wave 4, Agent 4

## 1. Theorem PD applied to the subfamily n = 6m

**Setup.** For 1 ≤ j ≤ K = ⌊α log X⌋ let L_j(m) = 36j·m + (1 − 36j²) and B_j(X) = {m ∈ [2j, X] : L_j(m) prime}.

**Coprimality.** 1 − 36j² ≡ 1 (mod 36j), so gcd(36j, 1 − 36j²) = 1: each L_j is admissible, with residue class 1 mod 36j.

**First moment (Siegel–Walfisz).** Since 36K ≪ log X ≤ (log X)^A,
Σ_{j≤K} #B_j(X) ~ (X/log X)·Σ_{j≤K} 36j/φ(36j) = C_L^{(6)}·K·X/log X + o(X),
where C_L^{(6)} = lim_{K→∞} (1/K)Σ_{j≤K} 36j/φ(36j) exists by Wirsing's mean-value theorem (g(j) = 36j/φ(36j) is multiplicative, ≥ 1, bounded on averages) and equals ∏_p (1−1/p)Σ_k g(p^k)p^{−k} ≥ 1 > 0.

**Pair determinant.** L_{j₁}(m)·L_{j₂}(m) has determinant
Δ = 36j₁(1−36j₂²) − 36j₂(1−36j₁²) = 36(j₁−j₂)(1+36j₁j₂), |Δ| ≪ K⁴ = O((log X)⁴), well inside the level of distribution.

**Local factors (2D Selberg sieve).** With ω_p = #{roots of L_{j₁}L_{j₂} mod p}, the pair factor is ∏_p (1−ω_p/p)/(1−1/p)².
- p = 2: 36j ≡ 0, 1 − 36j² ≡ 1 (mod 2), so ω₂ = 0 and the factor is (1/2)^{−2} = **4**.
- p = 3: 36j ≡ 0, 1 − 36j² ≡ 1 (mod 3), so ω₃ = 0 and the factor is (2/3)^{−2} = **9/4**.
For p ∤ 36Δ, ω_p = 2 giving 1 − (p−1)^{−2} ≤ 1; for p | Δ, ω_p = 1 giving p/(p−1). Hence the singular series S(j₁,j₂) = 4·(9/4)·∏_{p≥5}(...) is ≪ log log X pointwise, and its average over pairs is O(1) (the ∏_{p|Δ} p/(p−1) factor has finite mean value).

**Bonferroni.** Second moment: Σ_{j₁<j₂} #(B_{j₁}∩B_{j₂}) = O(X) uniformly, so
#{m≤X : a(6m)>0} ≥ Σ_j #B_j − Σ_{pairs} ... ≥ (C_L^{(6)}α − Aα²/2)·X = c_6·X,
with c_6 > 0 for 0 < α < 2C_L^{(6)}/A. This is unconditional (Siegel–Walfisz needs no GRH). It gives ≫ X values of n = 6m with a(6m) > 0; it does **not** settle Erdős 479, which remains OPEN beyond this subfamily.

## 2. Covering primes for N > 54

For a zero N with covering primes Q = Q_in ∪ Q_out, Q_in = {q ∈ Q : q | N}: distinct primes of Q_in satisfy 2^{|Q_in|} ≤ N, so |Q_in| ≤ log₂ N. Given |Q| = |Q_in| + |Q_out| ≫ N^{1/5}/(log N)^{8/5}, and since log₂ N = o(N^{1/5}/(log N)^{8/5}),
|Q_out| ≥ |Q| − log₂ N ≫ N^{1/5}/(log N)^{8/5}.
So almost all covering primes do **not** divide N.

---
- Theorem PD on n = 6m gives c_6·X values with a(6m) > 0 unconditionally, c_6 > 0 for small α.
- Local factors: p = 2 → 4, p = 3 → 9/4; determinant 36(j₁−j₂)(1+36j₁j₂).
- Covering primes: |Q_out| ≫ N^{1/5}/(log N)^{8/5}; Erdős 479 stays OPEN.