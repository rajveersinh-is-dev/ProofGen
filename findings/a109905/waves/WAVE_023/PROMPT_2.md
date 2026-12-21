Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a brutally honest Programme B report for Project A109905 Wave 23 Agent 2:
**Best Purely Theoretical (Zero-Brute-Force) Lower Bound on an Additional Zero `N` of A109905.**
We have machine-verified in Lean 4 (zero `sorry`, std axioms):
- `no_zero_with_card_S_lt_twelve`: `∀ N > 0, a N = 0 → N ∉ {1, 6, 30, 54} → 24 ≤ survFactor N ∧ 12 ≤ |S(N)|`.
- `primorial_horn_one_bis`: `2^{|Q_in|} · 5^{|Q_ram|} ≤ N (N^2 + 4)`.
- `Q_out_prime_ge_seven`: every prime in `Q_out(N)` is `≥ 7`.
- `surv_zero_small`: `{1, 2, 3, 6}` are the only `n` with `|S(n)| = 0`.
1. **Compute the exact purely theoretical lower bound on `N`** from `24 ≤ survFactor N` alone! (Wait: check `N = 2^5 * 3 = 96` (`sf = 16`), `N = 2^4 * 3 * 5 = 240` (`sf = 24`), `N = 25` (`sf = 15`), `N = 49` (`sf = 35`), **`N = 29` (`sf = 27`!)** — OH!! For `N = 29` (prime!), `survFactor 29 = 27 >= 24`, so `24 <= survFactor N` ALONE only implies `N >= 29` (or `N >= 24`? Check `24 <= survFactor N` -> `N >= 26`, wait `N = 25` has `sf = 15 < 24`, `N = 26` has `sf = 11 < 24`, `N = 27` has `sf = 9 < 24`, `N = 28` has `sf = 10 < 24`, **`N = 29` has `sf = 27 >= 24`!**)).
2. **Add the `Q_out` / `P_N(k)` size constraint (`N` even, `|S(N)| >= 12`):**
   If `N` is even and `a(N) = 0`, every `k in S(N)` has `P_N(k)` divisible by some prime `q <= N/2` (from `a_eq_zero_iff_forall_exists_prime_dvd_le`, actually `q <= sqrt(P_N(k)) <= N/2 + 1`, with `q >= 7` if `q in Q_out`, `q >= 5` if `q in Q_ram`!).
   Can we prove `N >= 100` or `N >= 240` purely from `Q_in ∪ Q_ram` covering + `12 <= |S(N)|` without exhaustive search? Note honestly that **even `N` with `a(N) = 0` starts at `N >= 32` (`sf=16`) / `N >= 48` (`sf=8`) / `N >= 56` (`sf=20`) — wait: `N = 64` has `sf = 32 >= 24`, `N = 58 = 2*29` has `sf = 27 >= 24`!**
   Compare honestly:
   - Purely theoretical Lean-verified bound from `survFactor >= 24`: **`N >= 29`** (and **`N >= 58`** for even `N`, or check `N = 32, 34, 36, ...`!).
   - Cited computational OEIS bound: `N > 10^9` (`CITED_COMPUTATIONAL`).
3. **Explain clearly what separates a purely theoretical `N >= 10^k` bound from `N > 10^9`:** Why does `survFactor >= B` grow exponentially slower than `N` (because primes `p` give `survFactor p = p - 2 ~ p`, while `P_r#` has `survFactor(P_r#) ~ N / (loglog N)^2`!)?
End with a 3-line summary.