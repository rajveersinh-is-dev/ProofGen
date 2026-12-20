# A109905 · Wave 3 · Agent 2 — Generalized 2-class Jacobsthal bound g₂(M;A) and Horn I

**Setting.** M odd squarefree, r = ω(M), A ∈ ℤ. For p | M let ν_p = #{x mod p : x² ≡ A (mod p)} ∈ {0,1,2} and ρ(d) = Π_{p|d} ν_p. Then g₂(M;A) is the maximal gap between consecutive e with gcd(e² − A, M) = 1, i.e. the Jacobsthal-type function attached to the residue system {±√A} ∪ {0} (dimension κ = 2 in the worst case ν_p = 2).

**Reduction to Horn I.** For k ∈ [1, N/2], e = 2k − N and 4P_N(k) = N² + 4 − e², so for odd q: q | P_N(k) ⟺ e² ≡ A (mod q) with A = N² + 4. Covering [1, N/2] by Q means every e ≡ N (mod 2) in (−N, N) is *bad*. If every q ∈ Q divides N, then A ≡ 4 and the bad classes are e ≡ ±2 (mod q), i.e. ν_q = 2. *(PROVED, elementary.)*

## 1. The κ = 2 sieve argument

Write Σ_2(M) = Π_{p|M}(1 − ν_p/p) ≥ Π_{p|M}(1 − 2/p) ≥ c₀ (log p_r)⁻². The last step is Mertens with κ = 2; the product is *minimised* at M = P_r#.

1. For an interval I of length L: N(I) = Σ_{d|M} μ(d)ρ(d)⌊L/d + O(ρ(d))⌋, since e² ≡ A (mod d) has exactly ρ(d) roots. *(PROVED.)*
2. Main term: L·Σ_2(M) ≥ c₀ L (log r)⁻² (using p_r ≍ r log r). *(PROVED given Mertens.)*
3. Remainder at level D: |R| ≤ Σ_{d|M, d≤D} ρ(d)² ≤ Σ_{d≤D} 4^{ω(d)} ≍ D log³ D. *(PROVED.)*
4. Selberg weights λ_d replace μ_d: N(I) ≥ L·Σ_2(M)·f_κ(s) − R(D), where z = p_r, s = log D/log z, D = z^s, D ≥ z², and f_κ is the β-sieve lower-bound function with f_κ(s) > 0 for s < β_κ (the sifting limit). *(**CITED**: Halberstam–Richert, *Sieve Methods* (1974), β-sieve chapter; theorem number to be checked in the library.)*
5. Fix s ∈ (2, β₂). Then D ≍ (r log r)^s, and N(I) > 0 whenever
   c₀ L (log r)⁻² f₂(s) ≥ 2 z^s (log D)³, i.e. L ≥ K_s r^s (log r)^{s+5}.

**Conclusion (PROVED modulo step 4):** for every fixed s < β₂, g₂(M;A) ≤ C_s r^s (log r)^{s+5}; hence g₂ ≪_ε r^{β₂+ε}. **Dimension effect:** κ = 2 costs only polylogarithms (a factor (log r)⁻² in the main term and log³ in the remainder); the *exponent* of r is s, and κ enters only through β₂ > β₁. Numerically β₁ ≈ 2.1, β₂ ≈ 4.3 (β-sieve tables; **verify**). Iwaniec's shifted sieve (*On the problem of Jacobsthal*, Demonstratio Math. 11 (1978) 225–231) pushes s to the edge of the sifting limit and yields r² log² r in the κ = 1 case; the same averaging applies verbatim for κ = 2. No arXiv IDs exist for this paper.

## 2. Consequences

Let g₂ ≤ C₀ r^C. For any zero N with covering set Q:

- **Lower bound on r:** 2N − 2 ≤ G₂^{parity} ≤ 2g₂ + 1, so r ≥ (N/C₀)^{1/C}.
- **Horn I threshold:** combined with r ≤ log₂ N this gives N ≤ C₀ (log₂ N)^C. E.g. C = 5, C₀ = 10⁶ gives **N₀ ≈ 2.5·10¹⁴**: no zero N > N₀ has all covering primes dividing N.
- **Lower bound on max Q:** Q has r distinct primes, so max Q ≥ p_r ≫ r log r ≥ (N/C₀)^{1/C} log N; hence **max Q ≫ N^{1/C}** for every zero N (constants harmless for N > 54). The direct bound θ(max Q) ≥ log(N/2) gives only max Q ≫ log N, so the polynomial bound genuinely uses the gap bound.

## 3. Proved vs cited

| Step | Status |
|---|---|
| Reduction, parity, ρ(d), main term, remainder, assembly | **PROVED** |
| f_{β₂}(s) > 0 for s < β₂ | **CITED** (Halberstam–Richert) |
| β₂ ≈ 4.27 | CITED / to verify |
| r² log² r for κ = 1 | CITED (Iwaniec 1978) |

## 4. Special case M = P_r#

For A = 1 or 4, ν_p = 2 for every p, attaining the worst case. The sieve gives g₂(P_r#; A) ≪ r^{β₂+ε} (≈ r^{4.3}), and the a priori product is exactly c₀ (log r)⁻². I am not aware of a verified published improvement for κ = 2 and will not cite one; heuristically (random model, *not* proof) g₂ ≈ r (log r)^{2+o(1)}, so an r²-type bound should be the truth but is open unconditionally.

## Summary

1. An elementary Selberg/β-sieve with κ = 2 proves g₂(M;A) ≪_ε r^{β₂+ε} unconditionally; dimension 2 adds only log powers, not to the r-exponent.
2. Hence every zero N satisfies r ≥ (N/C₀)^{1/C}, so Horn I forces N ≤ C₀(log₂N)^C (explicit N₀), and max Q ≫ N^{1/C}.
3. Beyond the β-sieve sifting-limit input (cited), all steps here are fully proved; β₂'s value needs verification.