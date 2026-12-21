

# A109905 · Wave 8 · Agent 3
## Brun's **combinatorial** sieve for a self-contained bound g₂(M;A) ≪ r^{C₀}(log r)^{D₀}

**Setting.** A is a finite multiset of integers, |A| = X = r^{θ} (0 < θ ≤ 1), sieved by P(z) = ∏_{p<z} p, z = r^{η} (0 < η ≤ 1). For squarefree d | P(z): A_d = X/d + r_d, |r_d| ≤ C r^{α} τ(d)^{k}, and V(z) = ∏_{p<z}(1−1/p) = (e^{−γ}+o(1))/log z (dimension κ = 1). θ, α, k, η are the A109905 inputs (*verify*).

**1. Geometric partition.** z₀ = z > z₁ > … > z_J = 2, log z_j = e^{−j/λ} log z, J = λ log(log z/log 2). Mertens:

  V(z_{j−1})/V(z_j) = ∏_{z_j ≤ p < z_{j−1}} (1−1/p)^{−1} ≤ (1+o(1)) e^{1/λ} = A₀^{1/λ}, A₀ = e,

and ∑_{p∈P_j} 1/p = 1/λ + O(1/log z_j), uniformly since log z_j ≥ log 2. This is exactly where the pure sieve dies: it needs loglog z ≤ log s, but here s = θ/η is fixed while loglog z → ∞. The combinatorial sieve replaces s by the fixed λ.

**2. Truncation.** For d = d₁…d_J (d_j | P_j = ∏_{z_j ≤ p < z_{j−1}} p) put Ω_j(d) = Ω(d₁)+…+Ω(d_j) (= ω_j(d), d squarefree) and, for an integer b ≥ 1,

  μ⁺(d) = μ(d) if Ω_j(d) ≤ 2b+2j for all j, else 0; μ⁻(d) = μ(d) if Ω_j(d) ≤ 2b−1+2j, else 0.

**3. Level of distribution.** If d is admissible, d₁ has ≤ 2b+2 prime factors (each < z) and d_j ≤ 2 (each < z_{j−1}, j ≥ 2). Hence

  log D ≤ (2b+2) log z + 2∑_{i=1}^{J−1} log z_i = log z [2b+2+2∑_{i≥1} e^{−i/λ}],

and ∑_{i≥1} e^{−i/λ} = 1/(e^{1/λ}−1), so

  s₀ := log D/log z = 2b + 2 + 2/(e^{1/λ}−1) = 2b + 2/(1−e^{−1/λ}),

using 2+2/(e^{1/λ}−1) = 2e^{1/λ}/(e^{1/λ}−1) = 2/(1−e^{−1/λ}). **s₀ depends only on (b,λ)** — not on z, not on r. (Lower weights: s₀⁻ = s₀−1.)

**4. Main-term excess.** With X_j = ∑_{P_j} 1/p, interval j contributes E_j = ∑_{m=0}^{2b+2j} (−X_j)^m/m! ≤ e^{−X_j}(1 + X_j^{2b+2j+1}/(2b+2j+1)!) and ∏_j e^{−X_j} = (e^{M−γ}+o(1))V(z) with e^{M−γ} = 0.729 < 1. So the main term is ≤ X V(z)(1+E₂) with

  E₂(b,λ) ≤ ∏_{j≥1} (1 + (1/λ+o(1))^{2b+2j+1}/(2b+2j+1)!) − 1.

Take (b, λ) = (1, 1/2): terms 2⁵/5! = 0.267, 2⁷/7! = 0.025, 2⁹/9! = 0.001, so E₂ ≤ 0.301 < 1/2 unconditionally. (b = 0 gives ≈ 2.0 and fails.)

**5. Exponents.** s₀ = 2 + 2/(1−e^{−2}) = 4.313. Using τ(d)^k ≤ C_ε d^ε:

  g₂(M;A) ≤ K [ r^{θ}(log r)^{−1} + r^{α+η s₀(1+ε)} ].

Minimising over η (η = (θ−α−ε)/s₀ if α < θ; η → 0 if α ≥ θ):

  C₀ = max(θ, α) + ε,  D₀ = −1.

(Keeping the divisor sum instead gives D₀ = 2^{k}−1 in the α ≥ θ branch.) Horn I then eliminates M and yields max Q ≫ N^{1/C₀}/(log N)^{D₀/C₀} = N^{1/C₀}(log N)^{1/C₀}.

**Constants for Python verification:** s₀ = 4.313, E₂ ≤ 0.301, e^{1/λ} = 7.389, e^{M−γ} = 0.729, J = λ log(log z/log 2), and θ, α, k, η.

**Summary**
1. With λ = 1/2, b = 1, the combinatorial sieve gives a z-independent level s₀ = 4.313 and main-term excess E₂ ≤ 0.301 < 1/2.
2. Hence g₂(M;A) ≪ r^{C₀}(log r)^{D₀} with C₀ = max(θ,α)+ε, D₀ = −1, self-contained because V(z_{j−1})/V(z_j) ≤ e² is fixed.
3. Horn I gives max Q ≫ N^{1/C₀}(log N)^{1/C₀}; θ, α, k, s₀ and E₂ must be checked numerically.