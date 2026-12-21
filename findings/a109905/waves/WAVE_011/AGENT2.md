# A109905 Wave 11 Agent 2: Chen Switching Audit (25.0% → 25.5%)

**Target.** Wave 9: the 1-step Buchstab sum at BV level θ = 1/2 is flat at 4, i.e. 25.0%. The proposal is to replace 4 by 3.9171 (= 7.8342/2), giving 1/3.9171 = 0.255291, i.e. 25.5%. The arithmetic of the constant is PROVED; the reading "density = 1/constant" is CANDIDATE.

## 1. How 8 C₂ was beaten

BV alone, fed into the linear upper-bound sieve, gives exactly 8 C₂. Bombieri–Davenport (1966) reached 8 C₂, not less. The improvement to 7.8342 C₂ comes from the Chen/Pan line: Chen's weighted sieve on p + 2 = q₁q₂ with the switching identity, followed by a one-parameter optimisation of the weight (1 − ½·#{q | p+2, q ≥ …}). Crucially the distribution input stays BV at θ = 1/2; the gain is in the sieve functional, not in a stronger prime-distribution theorem. Please keep Chen's *lower* bound for P₂ (Chen's theorem) separate from this *upper* bound for twin primes: they are different optimisations of different functionals.

## 2. The modulus in the switched sum

Write p = k₁m + 1. Then

  n = (a p + b)/c = k₂ m + n₀,  n₀ = (a + b)/c ∈ ℤ,

because b ≡ −m₂ (mod c) and a = m₂, so a + b ≡ 0 (mod c). This is PROVED from the stated definitions and gcd(a,c) = 1.

If q₁ | n with q₁ ∤ k₂, then m ≡ −n₀ k₂^{-1} (mod q₁), hence

  p ≡ k₁ r + 1 (mod k₁ q₁).

So the BV modulus is q = k₁ q₁. With Y = k₂X ≤ X(log X)² and q₁ ∈ [Y^{1/3}, Y^{1/2}],

  q ≤ k₁ Y^{1/2} = X^{1/2}·k₁k₂^{1/2} ≤ X^{1/2}(log X)³.

The BV range is Y^{1/2}/(log Y)^B = X^{1/2}(log X)^{1−B}. Absorption therefore succeeds for B ≥ 4. Note |b| ≤ (log X)⁶ never enters the modulus: it enters only the residue r (mod k₁), the shift n₀, and additive error constants, all absorbed by the same log power for B a few larger. So YES: the BV threshold Y^{1/2}/(log Y)^B absorbs both k₁ ≤ (log X)² and |b| ≤ (log X)⁶. (Primes q₁ | k₂ are finitely many exceptions, O(τ(k₂)).)

## 3. Trust ledger

- **PROVED.** The identity n = k₂m + n₀; the modulus k₁q₁; the absorption above with B ≥ 4; 1/3.9171 = 0.255291.
- **CANDIDATE.** Numerical transfer of 3.9171. The local densities of A are *not* those of twin primes. For ℓ ∤ k₁c one has ω(ℓ) = 2 (two linear forms), but for odd ℓ | k₁ the condition p ≡ 1 (mod ℓ) forces ω(ℓ) = 1, contributing a factor (ℓ−1)/(ℓ−2) relative to 2C₂; primes ℓ | b can give ω(ℓ) = 1 as well. Since k₁ ranges to (log X)², the singular series is not literally flat in k₁, and a = k₂/g > 1 adds a congruence p₁p₂ ≡ b c^{-1} (mod a) in the switched sum. 3.9171 is the twin-prime optimum, not a universal one.
- **CITATION_GAP.** Exact provenance of 7.8342 and whether its derivation uses a mean-value theorem beyond BV (Pan's mean value theorem; Halberstam–Richert Ch. 9 double large sieve). I cannot check the 1978 sources in this environment. Any such result would carry the hypothesis "a bilinear mean-value estimate for the switched-sum error terms at level X^{1/2}", and I would mark it unverified, not PROVED.

**Summary.**
1. BV gives 8 C₂; the 7.8342 C₂ gain is a weighted-sieve optimisation at θ = 1/2, not a stronger distribution theorem.
2. The switched modulus k₁q₁ ≤ X^{1/2}(log X)³ is inside BV for B ≥ 4, so k₁ and b are absorbed; the local densities at ℓ | k₁ differ from twin primes by (ℓ−1)/(ℓ−2), so the numeric transfer is CANDIDATE.
3. The source-dependence of 7.8342 is a CITATION_GAP; the 25.5% figure should be labelled conditional until the source is verified.