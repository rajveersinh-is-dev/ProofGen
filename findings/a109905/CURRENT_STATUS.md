# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** OPEN
- **Completed Waves:** 4 (all 20 reports received across Waves 1–4 and audited line-by-line by Antigravity)
- **Next Wave:** Wave 5 (5 parallel OpenCode `subquadratic/subq-savant-1.4#high` agents)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`; verifying `prod_le_prod` cleanup)
- **Axiom Audit:** PASS (**85** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)

## Headline Unconditional Results Established (Waves 1–4)

| Result | Exact Statement | Status |
|---|---|---|
| **Lean 4 Library** | 85 audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, std axioms only) | **VERIFIED** |
| **Theorem PD** | `∃ c₀ > 0, ∀ large X, #{n ≤ X : a(n) > 0} ≥ c₀ X` (`c₀ ≈ 1/(16·Var(S)) ≈ 0.04425`, Siegel–Walfisz + 2D Selberg `z = X^{1/2-ε}` + Agent 1's effective `C_S` + Lean-verified `bonferroni_card_biUnion_ge`, `coprime_k_sq_sub_one`, `det_pair_linear_forms_ne_zero`) | **PROVED** (prose + Lean backbone) |
| **Theorem PD₆** | `#{m ≤ X : a(6m) > 0} ≥ c₆ X` (`c₆ ≈ 0.05720`, `c₆/c₀ ≈ 1.2925`; generalizes to `n = P_r#·m` approaching the Selberg Bonferroni ceiling `1/16 = 6.25%`!) | **PROVED** (prose + Lean backbone) |
| **Theorem J2** | `g₂(M; A) ≪ r⁵ (log r)⁸` for odd squarefree `M` (`r = ω(M) ≥ 2`), uniformly in `A ∈ ℤ` (modulo cited Halberstam–Richert β-sieve `f₂(5) > 0`, `β₂ ≈ 4.2665`). Yields `max Q ≫ N^{1/5}/(log N)^{3/5}`, kills Horn I above explicit `N₀`, and forces `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` | **PROVED** (modulo cited `f₂(5) > 0`) |
| **Closed Routes** | All-$\mathbb{Z}$ coverings (Thm C), poly/residue-class factorization (Thm 4.1 + corrected 4.3), singular-series suppression, naive Chebyshev on `M_n`, Kanold `3^r` for Horn I, pure Brun for `g₂` (`r^{(5.44+o(1))loglog r}`), bare 2nd moment (`28/27`), `2*3^b` simultaneous `{5,7,11,13}` immunity | **REFUTED / INCONCLUSIVE** |

## Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes NOT dividing `N` simultaneously covering `[1, ⌊N/2⌋]`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — faces the quadratic-prime / parity barrier for fixed `n`.
