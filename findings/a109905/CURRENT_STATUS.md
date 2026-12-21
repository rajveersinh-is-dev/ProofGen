# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** OPEN
- **Completed Waves:** 5 (all 25 reports received across Waves 1–5 and audited line-by-line by Antigravity)
- **Next Wave:** Wave 6 (5 parallel OpenCode `subquadratic/subq-savant-1.4#high` agents)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`; only benign `linter.style.header` copyright notices)
- **Axiom Audit:** PASS (**91** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)

## Headline Unconditional Results Established (Waves 1–5)

| Result | Exact Statement | Status |
|---|---|---|
| **Lean 4 Library** | 91 audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, std axioms only) | **VERIFIED** |
| **Theorem PD-PZ (Global!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/(8·Var) ≈ 8.844%` (all `k`), **`≥ 11.431%`** (`6 ∣ k`), and **`≥ 1/8 = 12.5%`** (fixed `r`, `k = P_r#·m ≤ (log X)²`, then `r → ∞`) — **for ALL `n ≤ X`**, both even and odd! Uses Siegel–Walfisz + 2D Selberg `z = X^{1/2-ε}` + Lean-verified `paley_zygmund_card_biUnion_ge` | **PROVED** (prose + Lean backbone; primorial-index `1/8` under W6 independent audit) |
| **Theorem PD / PD₆ (Bonferroni)** | `c₀ ≈ 4.422%`, `c₆ ≈ 5.716%` (`c₆/c₀ = 190/147 = 1.292517` exact) | **PROVED** (prose + Lean backbone) |
| **Theorem J2** | `g₂(M; A) ≪ r⁵ (log r)⁸` for odd squarefree `M` (`r = ω(M) ≥ 2`), uniformly in `A ∈ ℤ` (modulo cited DHR β-sieve `f₂(5) > 0`, `β₂ ≈ 4.266`). Yields `|Q| ≫ N^{1/5}/(log N)^{8/5}` and (via PNT `p_r ~ r log r`) `max Q ≫ N^{1/5}/(log N)^{3/5}` | **PROVED** (modulo cited `f₂(5) > 0`) |
| **Horn I-bis** | `Q_ram ⊆ {q prime : q ≡ 1 (mod 4)}`, so `2^{|Q_in|}·5^{|Q_ram|} ≤ N(N²+4)` (Lean-verified!), `|Q_in|+|Q_ram| ≤ (1 + 2/log₂ 5) log₂ N + o(1) ≈ 1.8614 log₂ N`, forcing `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` at CRT density `~2^{-r}` | **VERIFIED** (Lean bound) + **PROVED** (with J2) |
| **Closed / Refuted Routes** | All-`ℤ` coverings (Thm C), poly/residue-class factorization, singular-series suppression, naive Chebyshev on `M_n`, Kanold `3^r`, pure Brun for `g₂`, bare 2nd moment (`28/27`), `2·3^b` simultaneous `{5,7,11,13}` immunity, `Var = √2` coincidence | **REFUTED / INCONCLUSIVE** |

## Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes NOT dividing `N(N²+4)` simultaneously covering `[1, ⌊N/2⌋]`, overcoming Horn II CRT cost `~2^{-r}`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — Wave 6 targets Bombieri–Davenport `8 → 4` (`12.5% → 25%`), shifted-prime `u+v=n, uv=p-1` literature toward `1 - o(1)`, and a self-contained elementary `g₂(M; A) ≪ r^C` bound.
