Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp algebraic report for Project A109905 Wave 32 Agent 1:
**Complete `Q_out` & `Q_ram` Structure for `q ∈ {11, 13, 17, 19, 23, 29, 31}` and Generalized `Q_out`-Free Progression Obstruction.**
Recall our Lean-verified theorems (213 total): `seven_not_dvd_sq_add_four`, `seven_dvd_P_iff_of_mod_two_five`, `Q_ram_prime_ge_five`, `Q_out_prime_ge_seven`.
1. Prove cleanly: for any prime `q`, `q` can belong to `Q_ram(N)` (i.e., `q ∣ N^2 + 4`) for some `N` **if and only if** `q ≡ 1 (mod 4)` (in particular, `q ∈ {3, 7, 11, 19, 23, 31}` never ramify!).
   Verify explicitly for `q = 11` (`Q_out` iff `N ≡ ±1, ±4 mod 11`) and `q = 19` (`Q_out` iff `N ≡ ±1, ±4, ±8, ±9 mod 19`).
2. **Global small-prime question:** For any `N` with `a(N) = 0`, we know `Q_out(N) ∩ {2, 3, 5} = ∅`. Can **ALL** primes `q ∈ {7, 11, 13, 17, 19, 23, 29, 31}` simultaneously be **inert** (neither `Q_in`, `Q_ram`, nor `Q_out`) for infinitely many `N`?
   Prove by CRT that YES: in fact, choosing `N ≡ a_q (mod q)` with `(a_q^2 + 4 / q) = -1` for each `q ≤ Y` (`Y = c log N`) yields infinitely many `N` with **`Q_out(N) ∩ [2, c log N] = ∅`**, forcing `Q_out(N) ⊆ {q > c log N}`!
   Also check: for such `N`, `N` is coprime to every `q ≤ c log N` (so `N` is `c log N`-rough, meaning **`|S(N)| ~ N/2`**, NOT `N/(loglog N)^2` — wait: if `2, 3` are excluded so `6 ∣ N`, pick `N ≡ 0 mod 6` and inert at all `5 ≤ q ≤ c log N`!).
3. Compute the exact density of `(N mod q)` that are in `Q_in ∪ Q_ram ∪ Q_out` for `q ≡ 1 (4)` vs `q ≡ 3 (4)` (`(q+3)/(2q)` vs `(q+1)/(2q)`? Check!).
End with a 3-line summary.