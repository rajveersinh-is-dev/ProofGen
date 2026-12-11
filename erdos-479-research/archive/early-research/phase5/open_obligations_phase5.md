# Erdős Problem 479 — Phase 5 Open Mathematical Obligations

Despite substantial structural advances in Phase 5, the main conjecture (`Erdos479Statement`: `∀ k ≠ 1, (solutionSet k).Infinite`) remains **OPEN** on the unresolved domain
\[
K_{\mathrm{remaining}} = \mathbb Z \setminus \bigl(\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\}\bigr).
\]

## Primary Unresolved Bottlenecks

1. **Unbounded Prime Factors vs. Simultaneous Discrete-Log Alignment (`ExpFamAP` / `H_alt`)**:
   - No unconditional mechanism is known for fixed `k ∈ K_remaining` that constructs infinitely many odd composite `Q` with `2^Q ≡ k [ZMOD Q]` unless one imposes a deep prime-producing / Artin-like hypothesis (`ExpFamAP k`, `H_alt k`, or `H_analytic_anchored k`).
   - Any infinite family `Q_t` must simultaneously avoid finite prime-support barriers (`erdos_479_finite_support_barrier`) and have unbounded second-largest prime factor (`erdos_479_two_prime_growth_barrier`).

2. **Monomial Order Regime (`d ≥ 2`) in `orderOf (2 : ZMod (oddPart n)) ∣ C * n^d`**:
   - Phase 5 unconditionally closed the `d = 1` per-prime divisibility case (`finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n`, without `ω_o ≤ R`, via `(k^C - 1)` divisibility).
   - **Remaining gap (`d ≥ 2`)**: When `n = 2^a * p_1 * ... * p_r` satisfies `v_{p_i}(n) = 1` and `p_i^2 ∣ orderOf (2 : ZMod p_{i+1})`, triangularity forces `q < p` for odd divisors of `orderOf (2 : ZMod p)`, NOT finiteness of `n ∈ A k` without bounding `ω_o(n)`. Closing `d ≥ 2` without `ω_o ≤ R` remains OPEN (would rule out arbitrarily long chains `ord_{p_{i+1}}(2) ∣ C * p_i^2` inside `A(k)`).

3. **Wieferich-Order Dichotomy (`wieferichOrderPrimes k` vs. `outsideOrderIndex n`)**:
   - Phase 5 proved (`infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes`) that any infinite `A(k)` (`k ∉ {-1, 0, 1}`) forces EITHER unbounded `X(n) = Λ(n) / gcd(Λ(n), n)` OR infinitely many primes `p ∈ W_k^*` with `p^2 ∣ n ∈ A(k)`.
   - Ruling out or controlling both branches for fixed `k` remains open (connected to base-`k` Wieferich primes).

4. **Finite-`k` Multiplicity Gap (`k = 3`, `k % 6 ∈ {1, 3}` with `|2 - k| = p^m`)**:
   - While Phase 5 proved `|A(k) ∩ {n > 1}| ≥ 2` on a natural-density-`1` set of integers AND constructed infinite families (`85 ∈ A(2+5^m)`, `217 ∈ A(2+7^m)`, general CRT `(p, q)` pairs) inside the density-0 prime-power gap, infinitely many gap values (`k = 3`, `k = 21`, `k = 73`, ...) still lack a general theorem guaranteeing a second element `> 1` in `A(k)` (e.g., `k = 3` still has only `n = 1` known in `A(3)` up to `10^6` and `witness_4700063497_mem_A_three` from Phase 1 only gives ONE `> 1` solution for `k = 3`).

5. **Non-Prime-Power `c` Base-Power Transfer Infinitude**:
   - For `k = 2^(2^a)` or `k = 0` or `k = -1`, Phase 1–2 established infinite solutions; for `k = c^m` (`c ∈ K_remaining`), `exact_power_transfer_mem_A_iff` transfers infinitude IF infinitely many `t ∈ A c` align with `orderOf (2^t / c) ∣ m` mod primes `p ∣ m` — producing infinitely many *aligned* `t ∈ A c` in a fixed residue class of exponents remains conditional on `(A c).Infinite` with equidistribution.
