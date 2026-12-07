# Phase 8 — Next Research Frontier

Because **Erdős Problem 479 remains OPEN** on $K_{\mathrm{remaining}}$ after Phase 8, the frontier narrows to three concrete targets informed by the newly sharpened Phase 8 transfer graph and seed-reduction theorems.

---

## 1. Highest-Leverage Target: One Even or $5 \pmod 6$ Seed

Solving **even one** fixed parameter $k_0$ in either high-reachability transfer class immediately solves an infinite family inside $K_{\mathrm{remaining}}$:
1. **Even seed (recommended: $k_0 = 18$, $k_0 = -26$, or $k_0 = 6$)**:
   By `anchored_reciprocal_two_implies_infinite`, it suffices to prove:
   $$\forall B \in \mathbb{N},\quad \exists p \ne q > B \text{ odd primes}:\quad p \mid 2^{2q} - k_0 \ \land\ q \mid 2^{2p} - k_0.$$
   A proof for $k_0 = 18$ immediately propagates to $18^m$ for all even $m$ with $3 \nmid m$ and $\forall \text{ odd } p \mid m,\, \mathrm{ord}_p(2) \mid m \land \mathrm{ord}_p(18) \mid m$ (via `even_order_power_transfer_infinite`).
2. **Odd $5 \pmod 6$ seed (recommended: $k_0 = 53$ or $k_0 = -7$)**:
   A proof of `TrackFPairHypothesis 53` propagates via Phase 8's strictly stronger `odd_order_power_transfer_infinite` to $53^m$ for all odd $m$ with $\mathrm{ord}_q(4) \mid m \land \mathrm{ord}_q(2 \cdot 53^{-1}) \mid m$ (including $m = 3^r \cdot 7^a \cdot 19^b \cdot 4523^c$).

---

## 2. Missing Analytic/Algebraic Mechanism Needed in Phase 9

All elementary, CRT, Carmichael, LTE, covering-system, and non-coprime lifting attempts in Phases 1–8 hit the **non-cyclotomic prime-divisor congruence barrier**:
- Unlike $k = 2^i$ (where Fermat's Little Theorem gives $p \mid 2^{ip} - 2^i$ identically for all $p$) and $k = -2^i$ (where Bang's theorem on $\Phi_{2(n-i)}(2) \mid 2^n + 2^i$ controls $\mathrm{ord}_p(2)$), for $k_0 \in K_{\mathrm{remaining}}$ the value $2^n - k_0$ has no algebraic factorization yielding unbounded primes in a prescribed residue class mod $\mathrm{ord}_p(2)$ or $X(n)$.
- **Promising Phase 9 Directions**:
  1. **Non-multiplicative transfers into $c \equiv 1, 3 \pmod 6$ and $-(c^m)$**: Now that `odd_universal_transfer_obstruction`, `three_base_no_nontrivial_power_transfer`, and `finite_neg_power_transfer_domain` prove $t \mapsto m t$ cannot reach these classes unconditionally, any Phase 9 transfer expansion must use a non-linear or subset-specific map.
  2. **Conditional / GRH / Artin-style formalization**: Formalize an exact conditional proof of $(A(k_0)).\mathrm{Infinite}$ for $k_0 = 18$ or $k_0 = 6$ under the weakest standard analytic conjecture (e.g., prime-divisor density / Artin-type hypothesis for $2^p - k_0$), isolating the exact analytic gap cleanly.
  3. **Close sporadic gap multiplicities**: Extend the reciprocal-pair and 3-prime search beyond $300{,}000$ for the remaining single-witness gap values $k \in \{3, 9, -11, 27, -29, 33, -39, 73\}$ (following Phase 8's resolution of $k = 21$ via `3175999`).
