# Project A109905 — Research Ledger

Strict provenance ledger separating `VERIFIED` (ProofGen Lean kernel + standard axioms), `CANDIDATE` (unproved mathematical proposition), `EXPERIMENTAL` (deterministic finite check), and `REJECTED` (refuted, flawed, or inconclusive route with exact reason).

| ID | Wave | Status | Statement / Approach | Evidence / Exact Audit Reason |
|---|---|---|---|---|
| L001 | Base | `VERIFIED` | `Statement.lean`, `BasicLemmas.lean`, `Divisibility.lean` (27 baseline theorems, exact `109905.lean` match) | `lake build ProofGen.A109905.Main` exit 0; `#print axioms` std only |
| L002 | Base | `VERIFIED` | `4*P_n(k) + (n-2k)^2 = n^2 + 4` (`four_mul_P_add_sq`, `four_mul_P_int`) | MathMind `simplified_diff == 0`; ProofGen Lean `[propext, Quot.sound]` |
| L003 | Base | `REJECTED` | Brute-force scanning / random candidate hunting for $N > 10^9$ | Prohibited by mission rules; cannot resolve universal statement |
| L004 | Base | `VERIFIED` | `n^2 + 4` is never a square for `n > 0` (`not_isSquare_n_sq_add_four`) | ProofGen Lean `[propext, Classical.choice, Quot.sound]` |
| L005 | W1 | `VERIFIED` | `P_six_mul_mod_36`, `P_six_mul_mod_72_of_odd`, `P_six_mul_mod_72_eq_37_iff` (with necessary `j ≤ m`) | ProofGen Lean verified (std axioms); caught missing `j ≤ m` edge case |
| L006 | W1 | `VERIFIED` | Exact 2-adic classifications `two_dvd_P_iff`, `four_dvd_P_iff`, `eight_dvd_P_iff` (Agent 2 L4) | ProofGen Lean verified (std axioms) + sympy cross-check `e ≤ 4` |
| L007 | W1 | `VERIFIED` | `dvd_P_iff_sq_modEq_one_of_dvd` (`p ∣ n ⇒ (p ∣ P n k ↔ k^2 ≡ 1 [MOD p])`) | ProofGen Lean verified (std axioms) |
| L008 | W1 | `VERIFIED` | **Theorem C**: `not_dvd_P_of_dvd_k`, `exists_not_dvd_P`, `no_finite_covering`, `no_finite_covering_six_mul` | ProofGen Lean verified (std axioms); refutes all-$\mathbb{Z}$ covering classes |
| L009 | W1 | `VERIFIED` | `a_pos_of_three_mul_sub_eight_prime` (`k = 3`, `n ≥ 6`) | ProofGen Lean verified (std axioms) |
| L010 | W1 | `VERIFIED` | `exists_dvd_P_iff_legendreSym` (odd prime `p ≤ n`, `p ∤ n^2+4`) | ProofGen Lean verified (std axioms); Agent 5 proved `p ≤ n` necessary (`n=2, p=7`) |
| L011 | W1 | `VERIFIED` | Agent 1 algebraic suite: `P_two_mul_int`, `P_add_sub_P_int`, `P_add_add_P_sub_int`, `P_bezout_int`, `dvd_bezout_of_dvd_P_pair`, `linear_sub_discriminant_int`, `n_sq_add_four_eq_*` | ProofGen Lean verified (std axioms) + sympy `Bezout diff: 0` |
| L012 | W1 | `REJECTED` | Agent 1 Theorem 4.3 as stated (`g ∈ ℚ[m], g^2+4=q^2 ⇒ g ∈ {0, ±3/2}`) | **Counterexample:** constant $g = 8/3, q = 10/3$ gives $(8/3)^2+4 = 100/9 = (10/3)^2$. True statement: `g` must be constant (`g.natDegree = 0`), and over `ℤ[m]` only `g = 0` |
| L013 | W1 | `REJECTED` | Agent 4 R4 phrase *"every `P_n(k)` is `Q`-smooth"* | **Counterexample:** `n = 30`, `Q = {2,3,5,7}`, `P_30(12) = 217 = 7·31` (`31 ∉ Q`). True statement: `gcd(M, P_n(k)) > 1` |
| L014 | W1 | `REJECTED` | Brute-force covering search over `m` (Agent 5 recommendation #4) | Prohibited by mission rules |
| L015 | W1 | `REJECTED` | Direct application of Hough (2015) / BBMST (2022) / CF-T (2022) to interval covering | Hypotheses fail: finite interval, up to 2 classes per prime (non-distinct moduli); verified via arXiv (`1307.0874`, `1811.03547`, `2211.01417`, `1703.02133`, `2211.08548`) |
| L016 | W1 | `REJECTED` | Singular-series suppression ($\mathfrak{S}(n) \to 0$) as route to zeros | $\mathfrak{S}(n) \gg 1/\log n$ uncond., $\gg 1/\log\log n$ GRH (note: Agent 3 §1.4 $p^2 \mid n^2+4$ error term can be $O(\log\log\log n)$, not $O(1)$ — still $\ll n/\log^2 n$) |
| L017 | W1 | `REJECTED` | First-order Chebyshev/Bertrand bound on $M_n = \prod_k P_n(k)$ | Margin `(log 2 + γ - 1)n ≈ +0.2704n > 0`; half of mass carried by large prime factors `q ∈ (n/2, n^2/8)` |
| L018 | W1 | `REJECTED` | Bare second-moment quantifier swap for $|E(X)| = o(X)$ | Ratio `28/27 > 1` even under Hardy–Littlewood pair correlations |
| L019 | W1 | `REJECTED` | Naive "surviving fraction `1/(log z)^2 > 0` forbids interval covering" | Invalid barrier (Agent 4 §2.4): interval covering only needs uncovered residues outside `[0, n-2]` with `lcm(Q ∪ {2}) > n` |
| L020 | W1 | `CANDIDATE` | `a(n) = 0 ∧ n > 1 ⇒ n ≡ 6 (mod 12)` (`n ≡ 6 (mod 24)` for `6, 30, 54`) | Unproved pattern from only 3 data points |
| L021 | W1 | `CANDIDATE` | Uniform S-unit contradiction on `gcd(M, P_n(k)) > 1` (Agent 4 R6) | Requires uniform bounds with varying `Q`; unproved |
| L022 | W1 | `CANDIDATE` | Exact `lcm_covering_gt` (`n < Q.lcm id`) and `card_survivor_classes` | Proved in prose (Agent 4 §1.2, §2.3); queued for Wave 2 Lean formalization |
| L023 | W2 | `CANDIDATE` | Shifted-prime divisor-pair reformulation: `a(n) > 0 ↔ ∃ p prime, u+v=n ∧ uv=p-1` | New Wave 2 angle (Agent 3 + Agent 5) |
| L024 | W2 | `CANDIDATE` | Real quadratic field `K = ℚ(√(n^2+4))` norm-`-1` unit / Rabinowitsch-style obstruction | New Wave 2 angle (Agent 1) |
