# Project A109905 — Research Ledger

Strict provenance ledger separating `VERIFIED` (ProofGen Lean kernel + standard axioms), `CANDIDATE` (unproved mathematical proposition), `EXPERIMENTAL` (deterministic finite check), and `REJECTED` (refuted, flawed, or inconclusive route with exact reason).

| ID | Wave | Status | Statement / Approach | Evidence / Exact Audit Reason |
|---|---|---|---|---|
| L001–L011 | Base/W1 | `VERIFIED` | 49 baseline + Wave 1 theorems in `ProofGen.A109905.*` | `lake build` exit 0; `#print axioms` std only |
| L012 | W1 | `REJECTED` | Agent 1 Theorem 4.3 (`g ∈ ℚ[m] ⇒ g ∈ {0, ±3/2}`) | Counterexample: `g = 8/3, q = 10/3`. Corrected & Lean-verified as L025 |
| L013 | W1 | `REJECTED` | Agent 4 R4 phrase *"every `P_n(k)` is `Q`-smooth"* | Counterexample: `P_30(12) = 217 = 7·31`. Corrected: `gcd(M, P_n(k)) > 1` |
| L014 | W1 | `REJECTED` | Brute-force covering search over `m` | Prohibited by mission rules |
| L015 | W1 | `REJECTED` | Direct Hough/BBMST/CF-T on interval covering | Hypotheses fail (finite interval, 2 classes/prime) |
| L016 | W1 | `REJECTED` | Singular-series suppression (`S(n) → 0`) | `S(n) ≫ 1/log n` uncond., `≫ 1/log log n` GRH |
| L017 | W1 | `REJECTED` | First-order Chebyshev/Bertrand bound on `M_n` | Margin `+0.2704n > 0`; half mass in primes `q > n/2` |
| L018 | W1 | `REJECTED` | Bare second-moment quantifier swap for `|E(X)| = o(X)` | Ratio `28/27 > 1` even under pair correlations |
| L019 | W1 | `REJECTED` | Naive "density `1/(log z)^2 > 0` forbids interval covering" | Invalid barrier; finite intervals only need `M > n/2` |
| L025 | W2 | `VERIFIED` | `sq_add_four_poly_natDegree_zero` (`ℚ[X]`) & `sq_add_four_poly_int_eq_zero` (`ℤ[X]`) | ProofGen Lean verified (std axioms) |
| L026 | W2 | `VERIFIED` | `a_pos_of_four_mul_sub_fifteen_prime` & `a_pos_iff_exists_shifted_prime_factorization` | ProofGen Lean verified (std axioms) |
| L027 | W2 | `VERIFIED` | `P_add_mul_sub_eq`, `dvd_sub_or_add_of_dvd_two_P`, `not_dvd_two_P_of_ge_n` | ProofGen Lean verified (std axioms) |
| L028 | W2 | `VERIFIED` | `a_eq_zero_iff_forall_exists_prime_dvd_le`, `prod_covering_gt`, `lcm_eq_prod_of_pairwise_coprime`, `lcm_covering_primes_gt`, `lcm_q2_regression` | ProofGen Lean verified (std axioms) |
| L029 | W2 | `VERIFIED` | `2*3^b` suite: `P_two_mul_three_pow_six_mul`, `P_two_mul_three_pow_six_eq`, `five_not_dvd_*`, `seven_not_dvd_*`, `disc_two_mul_three_pow_zmod`, `isSquare_disc_*_add_orderOf`, `not_dvd_P_two_mul_three_pow_of_period` | ProofGen Lean verified (std axioms) + sympy table `q ∈ {5,7,11,13,17,19}` |
| L030 | W2 | `REJECTED` | Prompt sign `P_n(k) = +N(ε - k)` (caught by W2 Agent 1) | Counterexample `n=1, k=1`: `P_1(1)=1`, `N(ε-1)=-1`. True identity: `P_n(k) = -N(ε-k) = -N(k-ε)` |
| L031 | W2 | `REJECTED` | Odd CF formula `[n; overline((n-1)/2,1,1,(n-1)/2,2n)]` at `n = 1` | At `n = 1`, `√5 = [2; overline(4)]`; formula holds for odd `n ≥ 3` (verified `n ≤ 10, 30, 54`) |
| L032 | W2 | `REJECTED` | Naive `lcm_covering_gt` using `d^2 ≡ n^2+4 (mod 2)` at `q = 2` | Counterexample `n = 4, Q = {2}` (`lcm = 2 ≤ 4`); Lean regression `lcm_q2_regression` |
| L033 | W2 | `REJECTED` | W2 Agent 3 §1 claim *"gcd(d, n-d) = 1 when d(n-d)+1 prime"* | Counterexample: `n=8, d=2, n-d=6`: `2*6+1 = 13` prime, `gcd(2, 6) = 2 ≠ 1` |
| L034 | W2 | `REJECTED` | W2 Agent 3 §3 assumption `P(χ = 0) = 1/p` for `χ_p(n) = ((n^2+4)/p)` | Exact count is `z = 2` if `p ≡ 1 (mod 4)` and `0` if `p ≡ 3 (mod 4)`, with `∑_n χ_p(n) = -1` so `E[S_p] = 1 + 1/(p(p-1))` (product = `ζ(2)ζ(3)/ζ(6)`!) |
| L035 | W2 | `REJECTED` | Using Kanold `3^r` bound for Horn I (`ω(Q) ≤ log₂ N`) | `3^{log₂ N} = N^{log₂ 3} ≈ N^{1.585} ≫ N`; requires polynomial `g₂(M; A) ≪ r^C` |
| L036 | W3 | `CANDIDATE` | Unconditional positive lower density `#{n ≤ X : a(n) > 0} ≥ c₀ X` via Bonferroni + uniform Selberg pair sieve (`k ≤ c log X`) | Wave 3 Agent 3/5 audited: determinant corrected to `(k₁-k₂)(1+k₁k₂)`, cutoff corrected to `π(k²; k, 1)`; exact Euler product `C_S ≈ 5.335` (`E[S_p]=1+3/p²+O(1/p³)`); Wave 4 proving rigorous `∑ S(k₁,k₂) ≤ C_S K²` |
| L037 | W3 | `CANDIDATE` | Unconditional polynomial 2-class Jacobsthal bound `g₂(M; A) ≪ ω(M)^C` (kills Horn I unconditionally & proves `max Q ≫ N^{1/C}`) | Wave 3 Agent 2 β-sieve reduction (`β₂ ≈ 4.266`, `s = 5`); Wave 4 auditing elementary Brun vs β-sieve proof line-by-line |
| L038 | W3 | `VERIFIED` | `add_eq_sub_of_dvd_two_P_of_gt_half`, `card_dvd_P_le_two_of_gt_half` (`Divisibility.lean`) | ProofGen Lean verified (std axioms) |
| L039 | W3 | `VERIFIED` | `eleven_not_dvd_P_two_mul_three_pow_of_mod_5`, `thirteen_not_dvd_P_two_mul_three_pow_of_three_dvd`, `seven_or_thirteen_isSquare_disc_two_mul_three_pow`, `not_five_dvd_P_two_three_five_pow_iff` (`Congruences.lean`) | ProofGen Lean verified (std axioms) |
| L040 | W3 | `VERIFIED` | `bezout_k_one_sub_k_sq`, `coprime_k_sq_sub_one`, `det_pair_linear_forms`, `det_pair_linear_forms_ne_zero` (`PrimeExistence.lean`) | ProofGen Lean verified (std axioms) |
| L041 | W3 | `VERIFIED` | `sum_legendreSym_n_sq_add_four` (`Covering.lean`) | ProofGen Lean verified (std axioms) |
| L042 | W3 | `VERIFIED` | Complete odd-prime `p`-adic root count `c_{p^e}(n)` (Wave 3 Agent 1 §2) | Verified `p ∈ {3,5,7}`, `e ∈ {1..4}`, 3,107 cases (0 mismatches) |
| L043 | W3 | `REJECTED` | Wave 3 Agent 5 claim *"p ∣ A injects A/φ(A) into V(z) in `g₂`"* | Backwards sign: `ν_p = 1 < 2` makes `1 - ν_p/p = 1 - 1/p > 1 - 2/p`, so `Σ₂(M)` is *larger*, not smaller |
| L044 | W4 | `VERIFIED` | `P_odd_eq_sub_mul_succ`, `a_pos_of_five_mul_sub_twenty_four_prime`, `det_pair_six_mul`, `coprime_thirty_six_mul_sq_sub_one`, `bonferroni_card_biUnion_ge`, `horn_one_two_pow_card_le` | ProofGen Lean verified (std axioms); 85 total audited theorems |
| L045 | W4 | `PROVED` (prose) | **Theorem PD** (`#{n ≤ X : a(n) > 0} ≥ c₀ X`, `c₀ ≈ 0.04425 ≈ 1/(16·Var(S))`) & effective `∑_{k₁<k₂≤K} S(k₁,k₂) ≤ C_S K²` (Agent 1 zero-gap proof) | Verified `S ≤ g(k₁)g(k₂)g(k₂-k₁)g(1+k₁k₂)` (780 pairs), `∑ f₃(d)/d ≈ 11.5335`, `c₀` uses SW + Halberstam–Richert Thm 5.7 at `z = X^{1/2-ε}` (ineffective `X₀` only) |
| L046 | W4 | `PROVED` (prose) | **Theorem PD₆** (`#{m ≤ X : a(6m) > 0} ≥ c₆ X`, `c₆ ≈ 0.05720`, `c₆/c₀ = 1.2925`) & primorial limit `c_{P_r#} → 1/16 = 6.25%` | Verified via `sympy`: `C_L^{(6)} = (12/7) C_L ≈ 3.3318`, `avg S_6 ≈ 12.1295` |
| L047 | W4 | `PROVED` (cited `f₂(5)>0`) | **Theorem J2** (`g₂(M; A) ≤ K r⁵ (log r)⁸` for odd squarefree `M`, `r ≥ 2`, uniform in `A ∈ ℤ`), Horn I elimination, `max Q ≫ N^{1/5}/(log N)^{3/5}`, `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` | Pure Brun rejected (`r^{(5.44+o(1))loglog r}`); dimension-2 β-sieve at `s = 5 > β₂ ≈ 4.2665` succeeds |
| L048 | W5 | `VERIFIED` | `paley_zygmund_card_biUnion_ge`, `Q_ram_prime_ge_five`, `horn_one_bis_bound`, `horn_one_bis_combined_bound`, `S_two_class_density_le`, `odd_n_g2_shift_iff` | ProofGen `lake build ProofGen.A109905.Main` exit 0 (5915 jobs, 0 errors, 0 `sorry`); all 6 `#print axioms` std only (91 total) |
| L049 | W5 | `PROVED` (prose) | **Theorem PD-PZ**: Paley–Zygmund upgrade (`K = ⌊(log X)²⌋`) doubles Theorem PD: `c₀ = 1/(8·Var) ≈ 8.8441%`, `c₆ ≈ 11.4311%` (exact `c₆/c₀ = 190/147 = 1.292517`), and **global** `1/8 = 12.5%` via fixed-`r` primorial-index subset `k = P_r#·m ≤ (log X)²` (all `n ≤ X`, even and odd!) | Verified via exact `Fraction`/`sympy` check (`E[g_p] = 1 + (3p-z-2)/(p(p-1)²)`, `E[g] = 5.339105`, `Var = 1.413376`); independent W6 audit queued |
| L050 | W5 | `PROVED` (prose + Lean) | **Horn I-bis**: `Q_ram ⊆ {q prime : q ≡ 1 (mod 4)}`, `5^{|Q_ram|} ≤ N²+4`, `2^{|Q_in|}·5^{|Q_ram|} ≤ N(N²+4)`, `|Q_in|+|Q_ram| ≤ (1+2/log₂ 5)log₂ N + o(1) ≈ 1.8614 log₂ N`, forcing `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` at CRT density `~2^{-r}` | Lean-verified `Q_ram_prime_ge_five`, `horn_one_bis_bound`, `horn_one_bis_combined_bound` |
| L051 | W5 | `REJECTED` | W5 Agent 3 claim `Var = √2` (`1/(8√2) ≈ 8.84%`) & stray *"Erdős 479"* mention; W5 Agent 2 definitional flag on odd-`N` `A = (N²+4)/4` | Exact `Var = 1.413376 ≠ √2 = 1.414214` (0.06% coincidence); odd-`N` fixed by picking integer representative `A_int ≡ (N²+4)·4⁻¹ (mod M_odd)` (Lean-verified `odd_n_g2_shift_iff`); `max Q` exponent `3/5` comes from PNT `p_r ~ r log r` with `log r ≈ (1/5) log N` |
| L052 | W5 | `PROVED` (audit fix) | Exact linear-form elimination: `k₁ P_n(k₂) = k₂ P_n(k₁) + (k₁ - k₂)(1 + k₁ k₂)` and `gcd(k₂, (k₁-k₂)(1+k₁k₂)) = gcd(k₁, k₂)` | Verified via `sympy` for all `1 ≤ k₁, k₂ < 30`; enables Wave 6 Bombieri–Davenport `8 → 4` (`12.5% → 25%`) attack |
