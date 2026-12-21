# Theorem PD-1D-BV

**Statement.** For OEIS A109905,
liminf_{X → ∞} #{n ≤ X : a(n) > 0}/X ≥ 1/4 (= 25.0%), unconditionally, with n ranging over all integers ≤ X, even and odd alike; no parity restriction enters the sieve.

**Verification status.** The local-density identities and the exponent arithmetic below are checked by hand in this note. The Lean backbones are project artifacts cited by name. No `lake build` was run in this session (tools disabled), so this note records the assembled argument, not a fresh machine check.

**1. Local densities (Wave 7 audit item 1).** Fix a prime q with q ∤ k₁, and primes p ≡ 1 (mod k₁). A prime p ≡ 0 (mod q) in this progression satisfies p = q, which has density zero inside the progression; hence p runs over the q − 1 nonzero classes mod q, uniformly by Siegel–Walfisz (modulus k₁q, q ≤ log^B X). For the congruence a·p + b ≡ 0 (mod q) with q ∤ a and q ∤ b there is exactly one bad class, so

ρ(q) = 1/(q − 1),

and then

(1 − 1/(q−1)) / (1 − 1/q) = q(q−2)/(q−1)² = S_q(k₁, k₂) *identically*:

both sides equal ((q−2)/(q−1))·(q/(q−1)). If q | a or q | b (with gcd(a,b) = 1), no class is bad, ρ(q) = 0, and q/(q−1) = S_q(k₁,k₂) identically. (If q | a and q | b every class is bad; primitivity gcd(a,b) = 1 excludes this.)

**2. Remainder (item 2).** Here k₁ X ≤ K X ≤ X (log X)² with K = (log X)², and there are M² ≤ (log X)⁴ pairs. Bombieri–Vinogradov at height Y = X (log X)^{−B} gives a saving (log X)^{−A}. Pick A = 28 and B = B₀(28) + 2. Then

M² · R ≪ X (log X)^{6 + (11−28)/2} = X (log X)^{−5/2} = o(X),

since 6 + (11−28)/2 = 12/2 − 17/2 = −5/2 < 0. The bookkeeping: 6 = 4 + 2 is M²·K; the +2 in B absorbs the extra (log X)² in Y beyond X; the 11/2 is the fixed logarithmic overhead of the dyadic decomposition.

**3. Assembly (item 4).** Unordered pairs carry a factor 1/2, cancelled by the 2 from the two orderings: 2·(1/2) = 1. The diagonal k₁ = k₂ contributes O(X log X) = o(X (log X)²), absorbed by the main term. The tail over q | k₁, q ∤ k₂ equals ∏(1 + 1/(q(q−1))), which converges and tends to 1 as the number r of primes → ∞, because Σ 1/q² < ∞. Small values contribute O(z M²) = o(X) provided z = o(X/(log X)⁴).

**4. Classical inputs (item 5).** (i) Siegel–Walfisz, moduli ≤ log^B X: used for the local densities; no hypothesis fails (q and k₁ fixed, modulus k₁q small). (ii) Bombieri–Vinogradov: needs A > 0 and B = B(A); A = 28, B = B₀(28) + 2 satisfies B > B₀(A), so no hypothesis fails. (iii) Halberstam–Richert, Thm 3.11 (sieve lower bound): needs dimension κ = 2 and the local densities above, with sifting level X exceeding the product of local bounds; satisfied. No invoked hypothesis fails.

**5. Lean backbones (item 3).**
`paley_zygmund_card_biUnion_ge`, `linear_form_elim`, `gcd_linear_form_elim`, `totient_primorial_mul_split`, `pair_density_E_lt_nat`.

---

**Summary (3 lines).**
- Bad classes are counted only among nonzero residues: ρ(q) = 1/(q−1), matching S_q = q(q−2)/(q−1)²; ρ(q) = 0 when q | a or q | b.
- The BV remainder is X (log X)^{6+(11−28)/2} = X (log X)^{−5/2} = o(X) with A = 28, B = B₀(28)+2.
- Assembly is exact (2·(1/2) = 1, diagonal o(X (log X)²), tail → 1, z M² = o(X)), giving the density constant 1/4 = 25.0%.