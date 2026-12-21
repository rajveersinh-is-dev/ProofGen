# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** **OPEN** (neither `conjecture` nor `noAdditionalZeros` is unconditionally proved)
- **Completed Waves:** **10** (all 50 OpenCode `subquadratic/subq-savant-1.4#high` reports received and audited line-by-line by Antigravity)
- **Active Wave:** Wave 11 (`task-816`, 5 parallel OpenCode `subquadratic/subq-savant-1.4#high` agents)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`)
- **Axiom Audit:** PASS (**117** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)
- **MathMind DB:** 7/7 A109905 Waves 1–8 knowledge records persisted in `a109905.db`

## Headline Unconditional Results Established (Waves 1–10)

| Result | Exact Statement | Discovery / Diff | Status |
|---|---|---|---|
| **Lean 4 Library** | **117** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | Class 3 / Diff 3 | **VERIFIED** |
| **Theorem PD-1D-BV (Global!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` (**all `n ≤ X`**, even and odd, true unweighted natural density!), complete Lemmas A, B, C + Lean-verified backbones | Class 2 / Diff 4 | **PROVED** (prose + Lean backbone) |
| **Theorem J2-Brun (Zero-Black-Box!)** | `g₂(M; A) ≪ r^{11} (log r)^{14}` via from-scratch Brun `κ = 2` combinatorial sieve with exact `V(z_j)` cancellation & binomial identity (`E_total/V(z) ≤ 0.023881 < 0.5` at `b=2, δ=0.25, ε=0.01`, `s₀ ≤ 91/9 < 11` Lean-verified, `τ(d)=2^{ω(d)}` Lean-verified!) | Class 2 / Diff 4 | **PROVED** (zero black box! W11 A1 final display + A5 Lean formalization) |
| **1-Step Buchstab Flatness** | `F(s) - J(s)/s = 2 e^γ / s` identically for `1 ≤ s ≤ 4`: BV-only 1-step Buchstab cannot beat `4` (`25.0%`); Chen 1978 switching (`25.5%`) `CANDIDATE`, Wu BFI (`29.27%`) `CITATION_GAP`, EH (`50.0%`) | Class 3 / Diff 3 | **PROVED** (flatness) / **CANDIDATE** |
| **Exact Survivor Theorem `S(n)`** | `|S(n)| = (N_n - 1 + 1_{4∣n})/2`, zero set `{1, 2, 3, 6}`, `4 ∣ n ⇒ S(n) ≠ ∅`, prime `n ≥ 5 ⇒ 2 ∈ S(n)`, `1 - 2/p = (1-1/p)²(1-1/(p-1)²)` | Class 3 / Diff 2–3 | **VERIFIED** (Lean) + **PROVED** |
| **Horn I-bis, `Q_out` & Entropy Barrier** | `2^{|Q_in|}·5^{|Q_ram|} ≤ N(N²+4)` (Lean-verified), `Q_in ⊔ Q_ram ⊔ Q_out = Q` (Lean-verified), `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` (DHR) / `N^{1/11}/(log N)^{14/11}` (self-contained Brun), CRT density `∏_{q≤N/2}(1-2/q) ≍ (log N)^{-2}` | Class 3 / Diff 3 | **VERIFIED** (Lean) + **PROVED** |
| **Refuted / Blocked Routes** | Theorem C (all-`ℤ` coverings), poly factorization, smoothness/Baker (`ρ(2)=0.3069`, `P_30(12)=7·31`), divisibility closure (`6∣210`, `30∣210`), Kanold `3^r`, Brun pure sieve, 3-variable `W(n)` variance (diagonal `o(S₂)`), fixed-`k` Maynard–Tao (weighted only, `S₂²/S₄ = Θ(X)`), GRH/EH/Cramér alone | Class 3 / Diff 3 | **PROVED / REFUTED** |

## Exact Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes NOT dividing `N(N²+4)` covering `|S(N)| ≫ N/(loglog N)²` survivors at CRT density `~2^{-r}` (a massive large deviation against `∏(1-2/q) ≍ (log N)^{-2}`).
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — requires breaking the uniform quadratic-prime / parity barrier for `k(N-k)+1` over `1 ≤ k ≤ ⌊N/2⌋`.
