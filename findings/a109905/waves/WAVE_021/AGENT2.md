Prove (1 - 2/q)^{1/2} < 1 - 1/q: squaring both sides (both positive) gives 1 - 2/q < 1 - 2/q + 1/q², true. So a ramified prime is a *gain*, not a loss.

Programme B Report — A109905, Wave 21, Agent 2

**1. Local optimality (proved, elementary).**
For q ≥ 5: (q-2)/q < (q-1)/q since -2 < -1. Per unit of modulus, survivors are q-2, q-1, q-2 for `in`, `ram`, `out`(split). So the ranking is fixed: `in` < `out`(split) = tie < `ram` (best). Marginal log-survival per log-modulus: f_in = log(1-2/q)/log q, f_ram = log(1-1/q)/log q. Expanding, log(1-c/q) = -c/q - c²/(2q²) - …, so f_in/f_ram → 2 as q → ∞ (both → 0⁻, with f_in/f_ram = (2 + 2/q + …)/(1 + 1/(2q) + …)).

**2. The mixed-CRT loophole (proved).**
Fix N = M·P_r#, force each q | R (q ≡ 1 mod 4, p_r < q ≤ B) into Q_ram. Crucial point: a q in Q_ram is **not** in Q_out, so in the split-prime product it contributes (1-1/q) instead of (1-2/q)^{1/2}. Since (1-2/q)^{1/2} = 1 - 1/q - 1/(2q²) - … < 1 - 1/q (proved by squaring), the ram route is **strictly better** per prime than leaving q split. Expected survivor counts: ram q → q-1; split-outer q → q-2 (two residue classes, averaged). So the ram-constrained family gains ∏_{q|R} (q-1)/(q-2) > 1 relative to the plain primorial of the same size. Note the cost (2 CRT classes for N mod q) does not change the modulus exponent: it costs log q in log N either way, so density-per-bit is what matters, and ram wins locally.

**3. Optimal Covering Family Theorem.**
*Proved:* per-prime, Q_ram strictly dominates Q_out(split) and Q_in; the factor is ∏_{q|R} (q-1)/(q-2), which is → ∞ slowly (≈ ∏ (1 + 1/q)).
*Heuristic:* extending to P_s# of comparable size gives an exponent governed by Mertens-type sums; the ram-forced family multiplies the count by ∏ (1 + 1/(q-2)) over inert-to-ramified primes. Asymptotically this factor grows like a constant times ∏_{q ≤ B} (1 + 1/q)^{1/4-ish} log-factor, i.e. sub-polynomial in N but unbounded. So *any* Q_ram CRT choice beats the pure primorial, by a factor that is unbounded but grows slower than any power of N.

**Caveat:** this only counts survivors; it does not prove the residue set avoids F_cyc, so it is a density heuristic for the covering family, not a proof of infinitude.

**Summary**
1. Locally Q_ram (q-1)/q beats Q_out split (q-2)/q beats Q_in; the (1-2/q)^{1/2} < 1-1/q inequality confirms ram primes are a strict gain.
2. Forcing q into Q_ram via mixed CRT is strictly better than the same-size primorial, by ∏_{q|R}(q-1)/(q-2) > 1 (proved per prime; global product unbounded).
3. Optimal family: maximize ramified primes; the improvement is unbounded but sub-polynomial in N. Heuristic only — no infinitude claim.