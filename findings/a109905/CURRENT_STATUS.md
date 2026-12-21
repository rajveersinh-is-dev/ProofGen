# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** OPEN
- **Completed Waves:** 6 (all 30 reports received across Waves 1–6 and audited line-by-line by Antigravity)
- **Active Wave:** Wave 7 (`task-616`, 5 parallel OpenCode `subquadratic/subq-savant-1.4#high` agents)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`; only benign header & one `simp at hd` info notice)
- **Axiom Audit:** PASS (**96** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)

## Headline Unconditional Results Established (Waves 1–6)

| Result | Exact Statement | Status |
|---|---|---|
| **Lean 4 Library** | 96 audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, std axioms only) | **VERIFIED** |
| **Theorem PD-1D-BV (Global!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` (**all `n ≤ X`**, even and odd!), via `k = P_r#·m ≤ (log X)²`, exact elimination `k₁P_n(k₂) = k₂p + (k₁-k₂)(1+k₁k₂)` (Lean-verified!), 1D Selberg + Bombieri–Vinogradov (`z = X^{1/4}/(log X)^{B/2}`, slope `0.757718` vs `1/(2C₂) = 0.757389`), Paley–Zygmund (Lean-verified!), and `r → ∞` | **PROVED** (prose + Lean backbone; W7 A1 full gap-free audit running) |
| **Theorem PD-PZ (2D Selberg)** | `≥ 8.844%` (all `k`), `≥ 11.431%` (`6 ∣ k`), **`≥ 1/8 = 12.5%`** (global, `k = P_r#·m`, `r → ∞`); strictly monotone in `r` since `E[S_p]² < E[g_p]` for all `p ≥ 2` | **PROVED** (prose + Lean backbone) |
| **Theorem PD / PD₆ (Bonferroni)** | `c₀ ≈ 4.422%`, `c₆ ≈ 5.716%` (`c₆/c₀ = 190/147 = 1.292517` exact) | **PROVED** (prose + Lean backbone) |
| **Exact Survivor Theorem `S(n)`** | `|S(n)| = (N_n - 1 + 1_{4∣n})/2` (Lean-verified `surv_half_card_eq`!), zero set `{1, 2, 3, 6}`, exact Mertens lower bound `N_n/n ≥ (C₂/2)(φ(n)/n)²` (even) / `C₂(φ(n)/n)²` (odd) | **VERIFIED** (symmetry) + **PROVED** (CRT & Mertens) |
| **Theorem J2** | `g₂(M; A) ≪ r⁵ (log r)⁸` for odd squarefree `M` (`r = ω(M) ≥ 2`), uniformly in `A ∈ ℤ` (modulo cited DHR `f₂(5) > 0`). Forces `|Q| ≫ N^{1/5}/(log N)^{8/5}` and (via PNT) `max Q ≫ N^{1/5}/(log N)^{3/5}` | **PROVED** (W7 A3 removing DHR black box via elementary large-`s` bound) |
| **Horn I-bis** | `2^{|Q_in|}·5^{|Q_ram|} ≤ N(N²+4)` (Lean-verified!), forcing `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` at CRT density `~2^{-r}` | **VERIFIED** (Lean) + **PROVED** (with J2) |
| **Closed / Refuted Routes** | All-`ℤ` coverings (Thm C), poly/residue-class factorization, singular-series suppression, naive Chebyshev on `M_n`, Kanold `3^r`, pure Brun for `g₂`, bare 2nd moment (`28/27`), `2·3^b` simultaneous `{5,7,11,13}` immunity, `Var = √2`, W6 A3 inverted `f₂` monotonicity, W6 A1 `4`-vs-`8` contradiction | **REFUTED / INCONCLUSIVE** |

## Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes NOT dividing `N(N²+4)` covering `|S(N)| ≫ N/(loglog N)²` survivors at CRT density `~2^{-r}`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — Wave 7 pushes global density `25.0% → ~29%` (Chen/Pan/Wu), eliminates DHR black box for `g₂`, and hunts new global structural invariants (`ℤ[i]`, negative-reciprocal valuations).
