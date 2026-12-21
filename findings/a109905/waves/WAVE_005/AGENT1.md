# Project A109905 · Wave 5 · Agent 1
## Theorem PD, Paley–Zygmund upgrade (report)

**Inputs (Wave 4, unconditional).** (i) Σ_{k≤K}|A_k| ~ C_L K X/log X with C_L = ζ(2)ζ(3)/ζ(6) = 1.9436; (ii) Σ_{k₁<k₂≤K} S(k₁,k₂) ~ ½ E[S] K² with E[S] = 5.347, i.e. C_S' = 2.675; (iii) |A_{k₁}∩A_{k₂}| ≤ (8+ε) S(k₁,k₂) X/(log X)² + o(X/K²) at z = X^{1/2−ε}, D = X^{1−2ε}; (iv) U := ⋃_{k≤K} A_k ⊆ {n ≤ X : a(n) > 0}. Set K = ⌊(log X)²⌋.

**1. Second moment.** Let M(n) = Σ_{k≤K} 1_{n∈A_k}. The identity M² = M + 2Σ_{k₁<k₂} 1_{n∈A_{k₁}∩A_{k₂}} is exact, and Σ_n M(n) = Σ_k |A_k|. Since M vanishes off U,
(Σ_n M)² = (Σ_{n∈U} M(n)·1)² ≤ |U| · Σ_{n∈U} M(n)² = |U| (Σ_k|A_k| + 2Σ_{k₁<k₂}|A_{k₁}∩A_{k₂}|).
Hence |U| ≥ (Σ_k|A_k|)² / (Σ_k|A_k| + 2Σ_{k₁<k₂}|A_{k₁}∩A_{k₂}|). This is the claimed inequality, and it is correct as stated.

**2. Error budget at K = (log X)².**
(a) *Siegel–Walfisz*: k ≤ (log X)², and (log X)² ≤ (log(kX))^{2+o(1)}; the residue is 1 mod k, coprime, so SW with A = 2 applies uniformly. The total error O(K² X e^{−c√log X}) = O(X(log X)⁴ e^{−c√(log X)}) is o(X log X), since (log X)³ e^{−c√log X} → 0.
(b) *2D Selberg*: K² = (log X)⁴ ≤ D = X^{1−2ε}, so every modulus k₁k₂ sits under the level of distribution. Summed over K² pairs, the remainder X^{1−2ε}(log X)⁹ satisfies X^{−2ε}(log X)⁷ → 0 against X(log X)².
(c) *Small values*: 2zK² = 2X^{1/2−ε}(log X)⁴ gives 2X^{−1/2−ε}(log X)² → 0; likewise 2z/K = 2X^{1/2−ε}/(log X)² → 0. Nothing fails at K = (log X)².

**3. Factor-of-2 ledger.**

| Step | Expression | Check |
|---|---|---|
| 1 | cross-term 2 in M² | exact identity ✓ |
| 2 | #pairs K(K−1)/2 ≈ ½K²; Σ S ≈ ½E[S]K² | ✓ |
| 3 | 2 · 8 · ½E[S] = 8E[S] = 42.78 (= 16C_S' = 42.8) | ✓ |
| 4 | numerator (C_L K X/log X)² = C_L²X²(log X)² | ✓ |
| 5 | denominator leading 8E[S]·X(log X)² | ✓ |
| 6 | diagonal/off-diagonal = C_L/(8E[S] log X) = O(1/log X) | ✓ |

No factor of 2 is misplaced: the double count (2), the pair halving (½), and the sieve constant (8) combine to 8E[S], exactly the quoted 16C_S'.

**4. Constant.** |U| ≥ C_L²X²(log X)² / (8E[S]X(log X)² + O(X log X)) = X(C_L²/(8E[S]) + O((log X)^{−1})). So liminf #{n≤X: a(n)>0}/X ≥ C_L²/(8E[S]) = 3.7776/42.776 = **0.08831 (8.83%)**. Two corrections: (i) the quoted 8.84% is a rounding artefact; (ii) the identity with 1/(8 Var(S)) holds only for Var(S) := E[S]/C_L² = 1.4155, whereas the quoted 1.4133 yields 8.845% (0.16% off). Also note the exact monotonicity: for K = α log X the same ledger gives C_L²α/(C_L + 8E[S]α) ↑ C_L²/(8E[S]); the PZ bound is the α→∞ endpoint of the Wave-4 family, not a new constant.

**5. Checks I cannot certify from the inputs.** The values 5.72%, c₆ = 11.44% and the primorial limit 1/8 require local factors not given here. Necessarily, c_{P_r#} → 1/8 forces E[S_r] → (C_L^{(r)})²; since the global E[S] = 5.347 ≠ C_L² = 3.78, the restricted means must differ from the global one by a factor ≈ 0.71. That is plausible (small primes are frozen), but it is a conditional check, not a verification. The ordering 8.83% ≤ 11.44% ≤ 12.5% is consistent.

**Three-line summary.**
1. The Cauchy–Schwarz step and the factor-of-2 ledger are exact; no factor is misplaced.
2. All three error terms, SW included, are o(X(log X)²) at K = (log X)²; the diagonal is O(1/log X).
3. Unconditional lower density: **C_L²/(8E[S]) = 8.83%** (not 8.84%); the 6m and primorial numbers remain conditional on unprovided local factors.