# A109905 Wave 10 Agent 2: Maynard–Tao Weights on Lₘ(n) = Qᵣm·n + 1 − (Qᵣm)²

## 0. Correcting Wave 6 Agent 2
Each Lₘ(n) = aₘn + bₘ with aₘ = Qᵣm > 0, bₘ = 1 − aₘ² is affine in n, and the forms are distinct since the aₘ are. Admissibility: for p ≤ pᵣ, Lₘ(n) ≡ 1 (mod p): no root. For p > pᵣ, aₘ is invertible and Lₘ has exactly one root nₘ ≡ aₘ − aₘ⁻¹ (mod p), so the tuple is admissible iff these roots never exhaust ℤ/pℤ. Taking mⱼ = m₀ + jP with P = ∏_{p≤M} p collapses all roots mod each p | P (count 1 < p), and for p ∤ P the count is ≤ min(k, p−1). So an admissible subfamily exists. The assertion "A109905 is quadratic, not linear" is simply false; a different objection is needed.

## 1. Maynard's theorem (2015)
Let L₁,…,L_k be distinct admissible forms aᵢn+bᵢ, aᵢ > 0, (aᵢ,bᵢ) = 1, aᵢbⱼ ≠ aⱼbᵢ. Let wₙ ≥ 0 be the Selberg–Maynard weights supported on d₁⋯d_k ≤ R = X^{θ−δ}. For every ρ with 0 ≤ ρ < (θ/2)·M_k,

 ∑_{X≤n<2X} (∑ᵢ 1_{Lᵢ(n) prime} − ρ) wₙ > 0,

where M_k = sup_F (∑ᵢF(tᵢ))²/(∫F²∏dtᵢ/tᵢ) = log k − 2 log log k + O(1). Hence for a w-weighted positive proportion of n, at least ⌊ρ⌋+1 of the Lᵢ(n) are prime. With θ = 1/2, (θ/2)M_k ≈ ¼ log k.

## 2. Application: k = M, ρ = 1
ρ = 1 is reachable once ¼M_k > 1 (crudely k ≥ 55; from M_k ≈ log k − 2loglog k, k ≈ 5·10³ is safe). Write S₁ = ∑wₙ, S₂ = ∑wₙ², S₄ = ∑wₙ⁴, T₁ = ∑ᵢ∑_{Lᵢ prime} wₙ, L := ∑_d λ_d/∏φ(dᵢ). The standard sieve evaluation gives

 S₁ = XL²(1+o(1)), S₂ = XL⁴(1+o(1)), S₄ = XL⁸(1+o(1)), T₁/S₁ → (θ/2)M_k.

Hence (S₂)²/S₄ → cX with c independent of k: **the k-dependence cancels exactly**. All growth lives in T₁/S₁, i.e. in log k. For the count-density of A = {n : ∃i, Lᵢ(n) prime}:
- Cauchy–Schwarz: |A| ≥ T₁²/S₂ ≍ (log k)²X — vacuous for k ≥ 3.
- Hölder: |A| ≥ T₁^{4/3}/S₄^{1/3} ≍ (log k)^{4/3}X — vacuous.
- Truth: |A| ≤ X∑ₘ 1/(φ(Qᵣm)log X) → 0.

**Verdict: no.** Maynard's weight never certifies 25% of integers; the ¼ is only the exponent constant θ/2 in k. What it does certify is a weighted statement: ∑_A wₙ/∑wₙ ≥ T₁/S₁ ≥ ρ, which exceeds ¼ already for k ≥ 3 and exceeds 1 for k ≫ 1.

## 3. Comparison with PD-1D-BV (25.0%)
If PD-1D-BV is a weighted-proportion claim, Maynard wins: (¼)log k > ¼ for k ≥ 3. If it is a count-density claim, it is incompatible with the union bound and Maynard provides no rescue; the honest count bound is k/(log X) → 0. Where Maynard loses: the S₂/S₄ normalisation makes the count bound vacuous, and the aₘ = Qᵣm growth suppresses per-form density by 1/(Qᵣm log X).

---
- Correction: the tuple is linear, distinct, admissible (Wave 6's reason was wrong).
- Maynard–Tao certifies only a *weighted* density, ≥ ρ < ¼·M_k; it never gives 25% of integers.
- S₂²/S₄ = Θ(X) uniformly in k, so the ¼ threshold is an exponent, not a density; PD-1D-BV's 25.0% can only be weighted.