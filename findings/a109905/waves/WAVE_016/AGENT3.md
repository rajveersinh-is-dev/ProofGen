# A109905 Wave 16 Agent 3
## Weighted/switching sieves and truncation against `1/c_2 = 25.0%`

**Normalisation.** `c_2 = C` is the upper-sieve constant for the weighted count `X_n = Σ_k w_k 1_{P_n(k) prime}`; the density produced is `1/c_2`, so `C = 4` gives `25.0%` and `C = 3.9171` gives `25.53%`.

**§1 Moments are closed (PROVED, self-contained).** Assume `E[Y] = 1` and `E[Y^k] ≤ c_k` for all `k` with `c_k ≥ c_2^{k-1}`. The two-atom law `P(Y=0) = 1-1/c_2`, `P(Y=c_2) = 1/c_2` has `E[Y^k] = c_2^{k-1}` for every `k ≥ 1`, so it saturates every constraint simultaneously and attains `P(Y>0) = 1/c_2`. By duality it is a feasible certificate for the linear programme `max P(Y>0)`, hence the optimum is `1/c_2` and no moment of any order, and no truncation `P_n(k) ↦ P_n(k)·1_{P_n(k) > X^{1-ε}}` (which changes no density), can improve it. The moment route is unconditionally exhausted.

**§2 Signed and `n`-dependent weights (REFUTED).** Because the §1 certificate is feasible for every normalised functional, allowing `w_k ∈ R` leaves the dual optimum unchanged: sign freedom alone buys nothing, consistent with Wave 11 A3's optimality of nonnegative uniform weights. `n`-dependent weights help only if they add an *independent* inequality. Maynard–Tao weights `λ_d`, supported on `d | ∏ P_n(k)`, give `≥1` prime for a positive proportion of `n`, but that proportion is `exp(-O(k))`-type, far below `25%`, and is not a bound on `c_2`.

**§3 The only escape: a second, independent constraint (CANDIDATE).** Since `#{p : n prime} = #{p : n = P_2} − #{p : n = p_1p_2}`, one may combine an *upper* sieve for `P_2` with a *lower* sieve for the exactly-two-prime set; the second term enters negatively, so the two functionals are not both dominated by the two-atom law. This is precisely the switching/double-sieve mechanism. Replacing primes by `P_2` alone is useless here (it only enlarges the count and cannot certify `a(n) > 0`); the gain requires the negative exactly-two term.

**§4 The numerical constant (CITATION_GAP).** The claim `C ≤ 7.8342` for `2C_2`, i.e. `C ≤ 3.9171`, is plausible from the switching literature, but I cannot verify the exact constant or its attribution from the material at hand, so it is labelled CITATION_GAP, not PROVED. The exact lemma to check is the switching step in Halberstam–Richert Ch. 11 (Chen's theorem), as sharpened by Fouvry–Grupp: a uniform form of Bombieri–Vinogradov together with the Fundamental-Lemma error, uniform in `(a,b,c,k_1)`.

**§5 Uniformity in `k_1, k_2 ≤ (log X)^2` (PROVED, conditional on §4's lemma).** BV is `Σ_{q ≤ x^{1/2}(log x)^{-B}} max_{(a,q)=1} max_{y≤x} |π(y;q,a) − li(y)/φ(q)| ≪ x/(log x)^A` for every `A`. Taking the sieve level `D = X^{1/2}(log X)^{-(2+B)}` absorbs `k_1k_2 ≤ (log X)^4` inside the admissible modulus range; the log-power loss enters only the `o(1)` term. Hence uniformity in `k_1` is free, and the residual risk sits entirely in the `(a,b,c)`-uniformity of the switching remainder, not in the `k_1` range.

**Labels.** §1 PROVED; §2 REFUTED; §3 CANDIDATE; §4 CITATION_GAP; §5 PROVED conditional on §4.

**Summary.**
1. Moment, truncation and signed-weight routes are closed: `1/c_2` is already extremal.
2. Only the switching principle (an independent lower sieve for two-prime numbers, entering negatively) can lower `C` below `4`, and its uniformity in `k_1 ≤ (log X)^2` is free under standard BV.
3. Sharpest unconditional density: `25.0%` PROVED (Selberg); `25.53%` CANDIDATE, contingent on the unverified `C ≤ 3.9171` switching lemma.