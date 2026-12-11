# Phase 8 — Independent Approaches Outside `outsideOrderIndex` (`Track F`)

To test whether a proof for some fixed $k_0 \in K_{\mathrm{remaining}}$ exists outside the `outsideOrderIndex` framework, three independent approaches were investigated computationally ([independent_routes_probe.py](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/independent_routes_probe.py), [independent_routes_results.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/independent_routes_results.json)) and algebraically.

---

## 1. Route F1: Elementary $p$-adic Teichmüller Valuation Cap

- **Proposed construction**: Choose a fixed seed $k_0$ with high small-prime valuation $v_p(k_0^{\mathrm{ord}_p(k_0)} - 1)$ (e.g., $k_0 = -26$ with $p = 3, 5$; $k_0 = 18$ with $p = 7$; $k_0 = 53$ with $p = 3$) and grow $n = c \cdot p^r$ via Lifting the Exponent (LTE), analogous to $k = -1, n = 3^r$.
- **Computational check**: Observed LTE chains in `independent_routes_results.json` include `[2, 6, 18, 54]` and `[2, 10, 50]` ($k_0 = -26$), `[2, 14, 98, 686]` ($k_0 = 18$), `[3, 15, 75]` ($k_0 = -7$), and `[3, 15]` ($k_0 = 53$). Every chain terminates at the exact cap $e \le v_p(k_0^{\mathrm{ord}_p(k_0)} - 1)$.
- **Exact refutation & new Lean theorem (`padic_teichmuller_prime_pow_cap`)**:
  Without mentioning `outsideOrderIndex` or `A k`, Euler's theorem $\varphi(p^e) = p^{e-1}(p - 1)$ directly proves:
  $$p^e \mid n \ \land\ p^e \mid 2^n - k_0 \implies p^e \mid k_0^{p - 1} - 1.$$
  $p$-adically, $n \equiv 0 \pmod{p^e}$ forces $2^n \pmod{p^e}$ into the $(p-1)$-th roots of unity (Teichmüller subgroup $\mu_{p-1}$). For any fixed $k_0 \notin \{-1, 0, 1\}$, $k_0^{p-1} - 1 \ne 0$, capping every prime power unconditionally.
- **Status**: **Rejected as an infinite route**; proved as an independent finite-valuation barrier.

---

## 2. Route F2: Covering Congruences on the Exponent $n$

- **Target $k_0$**: Even parameters ($k_0 = -26, 18, 6, -6, 10$) or $k_0 = 53$.
- **Proposed construction**: Cover an arithmetic progression $n \equiv a \pmod M$ by a finite covering system $\{r_i \pmod{\mathrm{ord}_{p_i}(2)}\}$ so every $n$ in the progression acquires prime factors dividing $2^n - k_0$.
- **Adversarial refutation**:
  A covering system only guarantees that *at least one* prime $p_i$ from a finite set $P$ divides $2^n - k_0$. By contrast, $n \in A(k_0)$ requires *every* prime power $p^{v_p(n)}$ dividing $n$ to divide $2^n - k_0$. Restricting $n$ to be $P$-smooth is unconditionally finite (`erdos_479_finite_support_barrier`), while allowing primes $q \notin P$ to divide $n$ removes $q$ from the finite covering system and reintroduces $q \mid 2^n - k_0$ and $n \equiv e_q \pmod{\mathrm{ord}_q(2)}$.
- **Status**: **Rejected** (structural mismatch between existential prime covering and universal divisor condition).

---

## 3. Route F3: Cyclotomic / Zsigmondy Factorization & Dynamical Orbits $T_k(n) = 2^n - k$

- **Target $k_0$**: Structured algebraic values ($k_0 = \pm 3^a$, $k_0 = 2 \cdot 3^{2c} = 18$, $k_0 = 2^a \pm 1$, $k_0 = 2 \pm p^e$) and dynamical images $m = T_k(n) = 2^n - k_0$.
- **Findings**:
  1. For $k_0 \notin \{\pm 2^i\}$, $2^n - k_0$ has no unbounded-degree cyclotomic factorization (any algebraic difference-of-powers factorization $2^{d m} - b^d$ has fixed $d$ bounded by the $d$-th root multiplicity of $|k_0|$).
  2. For Zsigmondy primes $p \mid \Phi_N(2)$ dividing $2^n - k_0$, $p \mid 2^{n \bmod N} - k_0$: unless $n \bmod N$ is fixed (making $p$ bounded) or $2^{n \bmod N} - k_0 = 0$ (impossible for $k_0 \ne 2^r$), Bang/Zsigmondy does not generate unbounded prime divisors of $2^n - k_0$.
  3. On dynamical orbits `m = 2^n - k_0`, `trackF_tk_mem_iff_pow_eq_one` requires $\mathrm{ord}_m(2) \mid m - n$, and `trackF_tk_prime_image_not_mem` blocks large prime images. On the positive side, reciprocal pairs (`p ∣ 2^q - k_0 ∧ q ∣ 2^p - k_0`) produced `gap_twenty_one_second_witness` (`3175999 = 1069 * 2971 ∈ A 21`).
- **Smallest unresolved lemma**: `TrackFPairHypothesis k_0` (odd $k_0$) or `anchored_reciprocal_two_implies_infinite` (even $k_0$).
- **Status**: **Strongest partial result** (`gap_twenty_one_second_witness`, `padic_teichmuller_prime_pow_cap`); infinite fixed-$k_0$ construction remains open.
