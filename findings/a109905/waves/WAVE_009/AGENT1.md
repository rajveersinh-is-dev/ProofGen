# Proof audit: Theorem J2-Brun

**Scope.** Audited: the κ = 2 Brun lower-bound chain behind g₂(M; A) ≤ K r¹¹ (log r)¹⁴ at (b, δ) = (2, 0.25). Verdicts: **PASS** (recomputed here), **CONDITIONAL** (sound given unverified Wave-8 input), **FAIL** (arithmetic contradiction).

**Pre-check of the two numerics.** s₀ = (2b−1) + 2/(e^δ−1) = 3 + 7.0417 = 10.0417 < 11: correct. The series with T_j = 2j+2 has terms 0.00429, 0.00378, 0.00285, 0.00208, 0.00152, … and asymptotic ratio e^{1/2}(e/4)² = 0.762; total ≈ 0.019. The claim 0.0186 is correct to rounding.

**1. Cutoff C₁: PASS.** V(z_j)/V(z_{j−1}) = Π_{z_j ≤ q < z_{j−1}} (1−2/q)^{−1} ≤ exp(Σ 2/q + Σ 4/q² + …) ≤ exp(2δ+ε), provided C₁ is large enough both for uniform Mertens (Σ_{q∈P_j} 1/q ≤ δ+ε/4) and for Σ_{q≥C₁} 4/q² ≤ ε/2. Truncation multiplies V by the fixed constant Π_{q<C₁}(1−2/q)^{−1}; "O(1)" must be tracked explicitly, because K has to absorb it in Step 4.

**2. Match with HR (2.1.11): NOT CERTIFIED, FLAG.** I cannot verify the display or the numbering from the material at hand. Structurally the series is a lower-bound main term of the form V(z)(1−Σ), and the sign convention is consistent. But the sensitivity is severe: the truncation keeps ω(d₁)+…+ω(d_j) ≤ 2b−1+2(j−1), i.e. level 2j+1 at b = 2, whereas the series uses T_j = 2b+2(j−1) = 2j+2. With T_j = 2j+1 the same sum is ≈ 0.11, still < 0.5 but with margin ×4 instead of ×26. A missing factor 2, or (e^{2δ}−1)^{−1} = 1.54, or an extra 1/T_j would move 0.11 by 2–3: still < 0.5 for one such factor, not for two. This identity must be checked line by line against the actual HR display before the step is trusted.

**3. Worst case, V(z), and R: V(z) PASS; R CONDITIONAL.** z = p_{r+1} ≍ r log r, and Π_{q≤z}(1−2/q) ~ ½e^{−2γ}/(log z)² ≥ c/(log r)²: correct. For R: if ω(d) is the ordinary number of prime factors, Σ_{n≤x} 2^{ω(n)} ~ C x log x, so R ≤ C z¹¹ log z is correct. If ω(d) is the sieve dimension function with ω(q) = 2, the weight is 4^{ν(d)}, Σ_{n≤x} 4^{ω(n)} ~ C′ x (log x)³, and the claimed bound is short by (log z)². The same symbol ω is used in both senses; this must be pinned.

**4. Assembly: PASS conditional on 2 and 3.** L V(z) ≥ K c r¹¹ (log r)¹² and z¹¹ log z ≤ (1+o) r¹¹ (log r)¹²: exact asymptotic equality, zero slack, so K ≥ 4C/c + margin (c ≈ 0.158, so K ≈ 25C suffices) gives L V(z) ≥ 4R. Then S ≥ L V(z)(1−E_bound) − R ≥ ¼ L V(z) ≥ 1.

**5. Horn I and Q_out: CONDITIONAL.** With the Horns exhaustive and disjoint, elimination of Horn I leaves Q_out with S ≥ 1 per Horn, hence |Q_out| ≫ N^{1/11}/(log N)^{14/11}. The max bound is then a consequence, not an extra input: if all of Q_out were ≤ Y, then |Q_out| ≤ π(Y) ≤ Y/log Y, so Y ≥ X log X ≍ N^{1/11}/(log N)^{3/11}.

**Summary**
1. PASS: Step 1; V(z) in Step 3; the constants in Step 4; both numerics (10.0417 < 11; ≈ 0.019 < 0.5).
2. CONDITIONAL: Step 2 (T_j off-by-one sensitivity), the R bound (ω notation), Step 5 (Horn cover).
3. FAIL risk: if ω(q) = 2 is the meaning inside R, exponent 14 must become 16; pin the notation before sign-off.