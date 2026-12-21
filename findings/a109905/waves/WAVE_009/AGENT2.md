# Project A109905 Wave 9 Agent 2

## Explicit 1-Step Buchstab Upper Bound Beyond 4 (Can BV-Only Push Global Density Past 25.0%?)

### Baseline and normalization

Theorem PD-1D-BV gives liminf #{n ≤ X : a(n) > 0}/X ≥ 1/4 unconditionally from 1D Selberg + BV on A = {a p + b : p ≤ k₁X, p ≡ 1 (mod k₁)}, with z = X^{1/4}/(log X)^{B/2}, D = X^{1/2}/(log X)^B, and the pairing bound |A_{m₁} ∩ A_{m₂}| ≤ (4+o(1)) S'(k₁,k₂) X/(log X)². Since D ≈ X^{1/2}, the level is θ = 1/2 and 4 = 2/θ. In sieve normalization, z₂ = X^{1/2} gives s₂ = log D/log z₂ ≈ 1, and the trivial bound is V(z₂)F(1) = (e^{-γ}/log z₂)·2e^γ = 2/log D = 4/log X. The constant 4 is precisely the coefficient 2 relative to 1/log D.

### The two-sided Buchstab step

For 2 < z₁ < z₂: S(A,P,z₂) = S(A,P,z₁) − Σ_{z₁ ≤ q < z₂} S(A_q,P,q).

Upper: S(A,P,z₁) ≤ V(z₁)F(s₁), s₁ = log D/log z₁.
Lower: S(A_q,P,q) ≥ V(q)f(s_q), s_q = log(D/q)/log q.

Write q = D^t; then s_q = (1−t)/t. Since f(s) = 0 for s ≤ 2 and the formula lives on 2 ≤ s ≤ 4, only t ∈ [1/s₁, 1/3] contributes. Also V(q)/V(z₁) ≈ (log z₁)/(log q) = 1/(s₁t) and dπ(q)/... contributes dt/t, so

S(A,P,z₂) ≤ V(z₁)[F(s₁) − J(s₁)/s₁], J(s₁) = ∫_{1/s₁}^{1/3} f((1−t)/t) dt/t².

Comparing with the direct V(z₂)F(1) = V(z₁)(1/s₁)·2e^γ gives the ratio [s₁F(s₁) − J(s₁)]/(2e^γ).

### Exact evaluations

Substituting v = (1−t)/t: J(s₁) = ∫₂^{s₁−1} f(v) dv.

- s₁ = 3 (z₁ = D^{1/3}): J = 0, ratio = 3F(3)/(2e^γ) = 1. Exact tie.
- s₁ = 4 (z₁ = D^{1/4}): F(4) = (2e^γ/4)(1 + I), I = ∫₂³ log(t−1)/t dt ≈ 0.14722, so F(4) ≈ 1.02163; J(4) = 2e^γ I ≈ 0.5244. Ratio = (4·1.02163 − 0.5244)/3.56214 = 3.5621/3.5621 = 1.

### The tie is structural, not numerical

Since F(s) = (2e^γ/s)(1 + ∫₂^{s−1} log(t−1)/t dt) and J(s)/s = (2e^γ/s)∫₂^{s−1} log(u−1)/u du, one gets F(s) − J(s)/s = 2e^γ/s identically for 1 ≤ s ≤ 4. Every one-step Buchstab at level 1/2 therefore returns exactly 4/log X: 4 is the fixed point of the iteration, i.e. the parity barrier 2/θ. No BV-only pure-sieve step beats it (s₁ ∈ (3,4) interpolates the same flat value; beyond s₁ = 5 the F-formula changes and the f-range truncates).

### Chen switching: honest check

The escape is not a deeper sieve but switching. Let z = X^{1/3}. If n = a p + b has a prime factor q₁ > z (the least one), then n > q₁³ > X forces Ω(n) ≤ 2. Counting the bad set splits into q ≤ X^{1/3} (sieve) and q ∈ (X^{1/3}, X^{1/2}] where p ≡ −b a^{−1} (mod q), one residue class. The largest modulus needed is X^{1/2} = D: exactly level 1/2, so standard BV suffices, no BFI. The resulting constant is 7.8342 C₂ = 3.9171·S with S = 2C₂: 2.1% under 4, mapping to 25.5%. Caveat: I verified the exponent bookkeeping (level 1/2 is exactly sufficient), not the numeric constant 7.8342, which is the classical Halberstam–Richert value; the percentage translation uses the same normalization as PD-1D-BV.

### Summary

- BV-only one-step Buchstab is exactly flat at 4 = 2/θ, since F(s) − J(s)/s = 2e^γ/s identically.
- The only BV-compatible route past 25.0% is Chen switching, which needs level 1/2 for the surviving large prime and no BFI: 3.9171·S → 25.5%.
- Status: 25.0% unconditional (PD-1D-BV); 25.5% rests on the classical Chen constant, not re-derived numerically here.