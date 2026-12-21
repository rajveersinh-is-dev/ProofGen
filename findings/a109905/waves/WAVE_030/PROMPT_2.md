Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 30 Agent 2:
**Mod-8 / `3 mod 4` Parity Obstructions on `P_6` Survivors When `a(2m) = 0`.**
Recall our Wave 29 A1 exact congruences (for even `N = 2m`, `1 ≤ j ≤ m - 1`):
- `P_{2m}(2j) ≡ 1 (mod 4)` always, so the total multiplicity `n_3 + n_7` of prime factors `q ≡ 3 (mod 4)` dividing `P_{2m}(2j)` is **EVEN** (`0, 2, 4, ...`).
- If `m` is odd (`N ≡ 2 mod 4`), `P_{2m}(2j) ≡ 1 (mod 8)` for ALL `j` (`n_3, n_5, n_7` all same parity).
- If `m` is even (`4 ∣ N`), `P_{2m}(2j) ≡ 1 (mod 8)` for `j` even and `≡ 5 (mod 8)` for `j` odd.
Now combine this with our **zero-black-box Wave 25–26 theorem `P6-Brun-Richert`**:
for `N = 2m ≥ N_0`, `≥ c N / (log N)^2` distinct `k = 2j ∈ S(N)` (`N^{1/22}`-rough) satisfy `Ω(P_N(k)) ≤ 6`!
1. For each such `P_6` survivor `k = 2j ∈ H_6` with `a(2m) = 0`, `Ω(P_{2m}(2j)) ∈ {2, 3, 4, 5, 6}` and `n_3 + n_7 ∈ {0, 2, 4, 6}`.
   Specifically, **if `P_{2m}(2j)` is a semiprime (`Ω = 2`, i.e., `q_1 q_2`)**, then `q_1 ≡ q_2 (mod 4)` ALWAYS; and if `4 ∣ N` with `j` odd (`P ≡ 5 mod 8`), then `q_1, q_2` cannot be congruent mod `8`!
2. Does restricting `Q_out^* = Q_out ∩ [z, N/2]` into its `1 mod 4` and `3 mod 4` subsets (`Q_1, Q_3`) give ANY sharper covering/union-bound obstruction on `H_6` (for instance, forcing `Q_3` to be non-empty or forcing a lower bound on `∑_{q ∈ Q_1} 1/q` or `∑_{q ∈ Q_3} 1/q`)?
   Be brutally honest: check whether `Q_out^* ⊆ {q ≡ 1 (mod 4)}` satisfies `n_3 + n_7 = 0` identically (so NO lower bound on `Q_3` can follow!), and check the exact case `Q_out^* ⊆ {q ≡ 3 (mod 4)}` (here `n_3 + n_7` is even, so `Ω ∈ {2, 4, 6}` only — does that exclude `Ω = 3, 5`? Still allows `q_1 q_2`!).
3. State cleanly the exact **two-sided parity conclusion**: mod-4/mod-8 congruences create local factor-pattern rules but ZERO unconditional lower bound on `|Q_3|` or global obstruction to `a(2m) = 0`.
End with a 3-line summary.