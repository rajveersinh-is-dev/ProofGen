Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a **line-by-line adversarial proof audit** for Project A109905 Wave 25 Agent 1:
**Complete Zero-Black-Box Audit of Uniform-in-`N` `P_7(P_N(k))` Inside `S(N)` (`b=2, δ=0.25, c=1.01, s=22.1, α=0.50`).**
Exact corrected parameters (replacing W24 A2's `I(s)` and `S=(j+1)δ` typos):
- `A_N = {P_N(k) : 1 <= k <= floor(N/2)}`, `X = floor(N/2)`, `M = N^2/4 + 1`, `D = N^{0.99}`.
- `ρ_N(p) <= 2` for all odd `p`, `ρ_N(2) <= 1`.
- Peel off primes `< C_1 = 1000` (`P_0 = prod_{p < C_1} p = O(1)`): split `[1, X]` into residue classes mod `P_0` (keeping only `k` with `(P_N(k), P_0) = 1`, which preserves `V(C_1)` identically!). For every `p >= C_1`, `2/p <= 0.002`, so `(1 - 2/p)^{-1} <= exp(1.01 * (2/p))` (`c = 1.01`).
- Brun combinatorial sieve (`κ = 2`) on `[C_1, z)` with `z = D^{1/s}`, `s = 22.1`, blocks `[z_{j+1}, z_j)` where `z_j = z^{e^{-jδ}}`, `δ = 0.25`, `b = 2`:
  - Upper sieve `χ^+`: `s_0^+ = 2b + 2/(e^δ - 1) = 4 + 7.0416 = 11.0416`.
  - Lower sieve `χ^-`: `s_0^- = 2b - 1 + 2/(e^δ - 1) = 10.0416` (or `b_f = 6`, `s_0 <= 19.04 < 22.1`, `E_f < 10^{-9}`).
  - `S_j <= 2*(j+1)*δ = 0.5*(j+1)`, `T_j = 2b + 2j = 4 + 2j`, `E_u = sum_{j>=0} exp(1.01*S_j) * S_j^{T_j}/T_j! = 0.019013`.
- Richert weights `y = D^{0.50}`, `s' = log(D/p)/log z >= 11.05 > 11.0416` for all `z <= p < y`:
  - `I_bare(22.083, 0.5) = 2*(log(11.0416) - 1 + 2/22.083) = 2.9845`.
  - `R = (1 + E_u)/(1 - E_f) <= 1.0191`.
  - `Ω < R * I_bare + 4/0.99 = 3.0415 + 4.0404 = 7.0819 < 8` (`P_7`!).
- **AUDIT EVERY SINGLE STEP ADVERSARIALLY:**
  1. Check the `p < C_1` peeling step: does splitting `k` mod `P_0` multiply the remainder `∑_{d <= D} |r_d|` by `P_0`? (Is `P_0 = O(1)` absorbed into `o(X / (log N)^2)`? Check `D = N^{0.99}` vs `X = N/2`!)
  2. Check `S_j <= 2(j+1)δ` when `p` ranges over `[z_{j+1}, z_j)`: by Mertens, `∑_{z_{j+1} <= p < z_j} 2/p = 2δ + O(1/log z_{j+1})`. **WHOA! Check the small blocks near `C_1`!** Since `z_{j+1} >= C_1` is FIXED (`C_1 = 1000`), `O(1 / log C_1)` is NOT `→ 0` unless `C_1 = C_1(N)` grows slowly (e.g., `C_1 = loglog N`?! No, `P_0` would grow too fast! Just pick **`C_1` a sufficiently large absolute constant** so `∑_{z_{j+1} <= p < z_j} 2/p <= 2δ + 0.005` — **WAIT**: verify by Mertens `O(1/log C_1)` handles ALL blocks down to `C_1`, and `S_j = ∑_{i=0}^j (2δ + 0.005)` still gives `E_u < 0.05`!).
  3. Check `p^2 ∣ P_N(k)` (`e >= 2`) contribution for `z <= p < y`: `∑_{p >= z} (2 X / p^2 + 2) << X / z + y = o(X / (log N)^2)`!
  4. Check `k ∈ S(N)` deletion (`card_non_survivor_dvd_ge_z_le`).
  5. Give an honest verdict: is **zero-black-box uniform-in-`N` `P_7` inside `S(N)`** completely watertight, or is there ANY remaining hidden lemma?
End with a 3-line summary.