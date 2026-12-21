Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp structural/algebraic Programme B report for Project A109905 Wave 24 Agent 4:
**Universal Prime-Forcing Families & Pushing the Purely Theoretical Lower Bound Beyond `N >= 29`.**
We verified in Lean 4:
- `no_zero_with_card_S_lt_twelve`: `∀ N > 0, a N = 0 → N ∉ {1, 6, 30, 54} → 24 ≤ survFactor N ∧ 12 ≤ |S(N)|`.
- In Wave 23, pure `24 ≤ survFactor N` alone gave `N >= 29` (and `N >= 58` for even `N`).
1. **Immediate prime-killing lemma:** For EVERY prime `N >= 2`, `k = 1` lies in `[1, floor(N/2)]` (wait: check `N = 2`: `floor(2/2) = 1`; `N >= 3`: `1 <= floor(N/2)`!) and `P_N(1) = 1 * (N - 1) + 1 = N`, which is prime! Hence **`a(N) >= N > 0` for every prime `N`!** That immediately kills `N = 29, 31, 37, 41, ...`!
2. **Test other universal small-`k` prime-forcing rules:**
   - `k = 2`: `P_N(2) = 2N - 3` (for `N >= 4`).
   - `k = 3`: `P_N(3) = 3N - 8` (for `N >= 6`).
   - `k = 4`: `P_N(4) = 4N - 15` (for `N >= 8`).
   - For `N = 2*p` (`p` odd prime): `survFactor(2p) = p - 2`, so `survFactor(2p) >= 24 ==> p >= 26 ==> p >= 29 ==> N >= 58`.
   - For `N = 2^a`: `survFactor(2^a) = 2^{a-1} >= 24 ==> a >= 5` (`N = 32 -> sf = 16 < 24`, **`a >= 6 ==> N >= 64`!**).
   - For `N` odd with `N >= 29`: check **`30` (known zero), `31` (prime), `32` (`sf=16`), `33` (`sf=9`), `34` (`sf=15`), `35` (`sf=15`), `36` (`sf=6`), `37` (prime), `38` (`sf=17`), `39` (`sf=11`), `40` (`sf=12`), `41` (prime), ...** — wait: what is the **smallest non-prime `N`** with `survFactor(N) >= 24`?! (Check `N = 33, 35, 39, 45, 49`! `49 = 7^2 -> sf = 7*5 = 35 >= 24`, `39 = 3*13 -> sf = 11`, `45 = 9*5 -> sf = 9`, `51 = 3*17 -> sf = 15`, `55 = 5*11 -> sf = 27 >= 24`! So **`N = 49`** is the smallest non-prime with `sf >= 24` — AND `P_49(2) = 95` composite, `P_49(4) = 181` prime!)
3. **Explain the honest structural ceiling:** What general theorem (without listing `n` one by one) pushes the pure-theory lower bound on an additional zero past `N >= 29`? Clearly distinguish general theorems from finite-list case elimination!
End with a 3-line summary.