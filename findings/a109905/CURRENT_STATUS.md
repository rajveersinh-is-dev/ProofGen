# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** **OPEN** (neither `conjecture` nor `noAdditionalZeros` is unconditionally proved)
- **Completed Waves:** **9** (all 45 OpenCode `subquadratic/subq-savant-1.4#high` reports received and audited line-by-line by Antigravity)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`)
- **Axiom Audit:** PASS (**111** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)
- **MathMind DB:** 7/7 A109905 Waves 1–8 knowledge records persisted in `a109905.db` (respecting `anti_conflation_policy`)

## Headline Unconditional Results Established (Waves 1–9)

| Result | Exact Statement | Discovery / Diff | Status |
|---|---|---|---|
| **Lean 4 Library** | **111** audited theorems in `ProofGen/A109905/` (exact `109905.lean` statement, zero `sorry`, zero `native_decide`, std axioms only) | Class 3 / Diff 3 | **VERIFIED** |
| **Theorem PD-1D-BV (Global!)** | `liminf_{X→∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` (**all `n ≤ X`**, even and odd!), with complete Lemmas A, B, C + Lean-verified backbones (`paley_zygmund_card_biUnion_ge`, `linear_form_elim`, `gcd_linear_form_elim`, `totient_primorial_mul_split`, `pair_density_E_lt_nat`, `selberg_bernoulli_factor_le`, `phi_mul_ge_mul_phi`) | Class 2 / Diff 4 | **PROVED** (prose + Lean backbone) |
| **1-Step Buchstab Flatness** | `F(s) - J(s)/s = 2 e^γ / s` identically for `1 ≤ s ≤ 4`: BV-only 1-step Buchstab cannot beat `4` (`25.0%`); Chen switching (`3.9171 → 25.5%`) `CANDIDATE`, Wu BFI (`3.416 → 29.27%`) `CITATION_GAP`, EH (`50.0%`) | Class 3 / Diff 3 | **PROVED** (flatness) / **CANDIDATE** |
| **Theorem J2-Brun (Self-Contained!)** | `g₂(M; A) ≪ r^{11} (log r)^{14}` via Brun's `κ = 2` combinatorial sieve (`(b, δ) = (2, 0.25)`: `s₀ = 10.04 < 11`, `E = 0.1085 < 0.5` at tighter `T_j = 2j+1`; `(b, δ) = (3, 0.25)`: `E = 0.00298`, `s₀ = 12.04`); sharper cited DHR `r⁵(log r)⁸` | Class 2–3 / Diff 4 | **PROVED** (modulo HR Thm 2.1 display check) |
| **Exact Survivor Theorem `S(n)`** | `|S(n)| = (N_n - 1 + 1_{4∣n})/2`, zero set `{1, 2, 3, 6}`, `4 ∣ n ⇒ S(n) ≠ ∅`, prime `n ≥ 5 ⇒ 2 ∈ S(n)`, `1 - 2/p = (1-1/p)²(1-1/(p-1)²)` | Class 3 / Diff 2–3 | **VERIFIED** (Lean) + **PROVED** |
| **Horn I-bis & `K`-Splitting** | `2^{|Q_in|}·5^{|Q_ram|} ≤ N(N²+4)` (Lean-verified!), `legendre_split_of_dvd_P` (Lean-verified!), `v_q = (1+χ_D(q))v_q((N-1)!) + O(log_q(N²/4))`, forcing `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` at CRT density `~2^{-r}` | Class 3 / Diff 3 | **VERIFIED** (Lean) + **PROVED** (with J2) |
| **Conditional & Refuted Routes** | GRH, EH (`50%`), Cramér alone fail for all large `N`; weakest standard sufficient conjecture is uniform Bateman–Horn for `k(N-k)+1` in `D = N²+4`. Closed: Theorem C, poly factorization, smoothness/Baker (`ρ(2)=0.3069`, `P_30(12)=7·31`), divisibility closure (`6∣210`, `30∣210`), Kanold `3^r`, Brun pure sieve, `2·3^b` `{5,7,11,13}` immunity | Class 3 / Diff 3 | **PROVED / REFUTED** |

## Exact Open Terminal Frontier
- **Outcome A (`conjecture`):** `∃ n > 0, a(n) = 0 ∧ n ∉ {1,6,30,54}` — requires `N > 10^9` with `|Q_out| ≫ N^{1/5}/(log N)^{8/5}` primes NOT dividing `N(N²+4)` covering `|S(N)| ≫ N/(loglog N)²` survivors at CRT density `~2^{-r}`.
- **Outcome B (`noAdditionalZeros`):** `∀ n > 0, a(n) = 0 → n ∈ {1,6,30,54}` — requires breaking the uniform quadratic-prime / parity barrier for `k(N-k)+1` over `1 ≤ k ≤ ⌊N/2⌋`.
