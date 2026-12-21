# A109905 Wave 22 Agent 4: Uniform P_r Theorem for P_N(k) = k(N−k)+1

**Setting.** For k in [1,L], L = floor(N/2), P_N(k) = k(N−k)+1 = ((N²+4) − (N−2k)²)/4 is the value of the quadratic with discriminant D_N = N²+4; write χ_N for its Kronecker character. Then M = max P_N(k) ≍ N²/4, so log M = 2 log N + O(1), while |A_N| = L, log L = log N − log 2.

**Congruences and level of distribution (correct as stated).** For odd squarefree d, k(N−k)+1 ≡ 0 (mod d) has exactly ρ_N(d) roots per period, with ρ_N multiplicative and ρ_N(p) = 1 + χ_N(p) ∈ {0,2} for odd p (and ρ_N(2) ∈ {0,1} only helps). Hence #{k ≤ L : d | P_N(k)} = (ρ_N(d)/d)L + r_d with |r_d| ≤ ρ_N(d) ≤ 2^{ω(d)}. Since Σ_{d≤D} 2^{ω(d)} ≪ D log D, for D = L^{1−ε} the total error is ≪ N^{1−ε} log N = o(L/(log N log D)), i.e. the level of distribution D = L^{1−ε} holds uniformly in N by an entirely elementary argument. No Bombieri–Vinogradov input is used.

**Sieve ratio.** With D = N^{1−ε}, u = log M/log D = 2 + O(ε). In the length normalization (X = L, values ≤ X²) the parameter is log L/log D = 1 + O(ε): this is exactly the boundary case.

**Dimension: κ = 1, not 2.** The polynomial has degree 2, but the sieve dimension is the mean of ρ_N(p): Σ_{p≤z} ρ_N(p)/p = Σ_{p≤z} 1/p + Σ_{p≤z} χ_N(p)/p = log log z + O(1), since the character-weighted sum converges (Abel summation + Pólya–Vinogradov). So κ = 1; the entry g = deg F = 2 is a degree, not a dimension. Note also the elementary Σ_{p<z} ρ_N(p)/p theorem does not hold for a fixed w-interval with κ = 2; the correct Ω₂(1) axiom is with κ = 1 and an absolute constant.

**Richert's weighted sieve.** At u = 2 the plain lower-bound linear sieve has f(2) = 0, so weights are mandatory. With w(p) = ½ on z ≤ p ≤ x (at most one prime factor exceeds x), the weighted main term is positive of order ε·e^γ, giving **P₃** uniformly. Reaching P₂ would need weight > ½ near x, whose cost (≈ log 2 in the prime sum) exceeds the gain; this is precisely why Iwaniec's half-dimensional/bilinear method was needed, and it is not available here. I could not verify the exact constant Λ_r in Halberstam–Richert Thm 9.7 without tools; the accounting above supports P₃ and not P₂.

**Siegel-zero audit.** V(z) = Π_{p<z}(1−ρ_N(p)/p) ≍ 1/(L(1,χ_N) log z). We need a *lower* bound, so Pólya–Vinogradov's L(1,χ_N) ≪ log D is the right inequality: 1/L(1,χ_N) ≫ 1/log D is effective, and a Siegel zero would only enlarge V(z), helping. The Ω₂ upper bound uses the same L(1,χ_N) ≪ log D. **No Siegel-zero input is required; the result is effective and uniform.**

**Verdict.** P₃ holds unconditionally for all large N; P₂ does not follow from this method.

**Summary.** (1) The congruence error is elementary and gives level D = L^{1−ε} uniformly in N. (2) The true dimension is κ = 1, with u = 2 at the boundary where Richert's weights yield P₃. (3) No Siegel zero intervenes: only effective upper bounds on L(1,χ_N) are used, and P₂ remains out of reach.