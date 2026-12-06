# Open Questions and Exact Mathematical Bottlenecks — Erdős Problem 479 (Phase 3)

## 1. Primary Open Problem
- **Erdős Problem 479 (`C-001`):** Prove or disprove that $A(k) = \{n \ge 1 : n \mid 2^n - k\}$ is infinite for every fixed integer $k \in K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$.
- By `erdos_479_reduced_to_remaining` (`ClosingReductions.lean`), proving `Erdos479Statement` reduces strictly to establishing, for every $k \in K_{\mathrm{remaining}}$, either:
  1. **$\mathcal{H}_{\mathrm{adjoin}}(k)$:** For every $n \in A(k)$, $\exists Q > 1$ coprime to $n$ with $\operatorname{ord}_{\operatorname{oddPart}(n)}(k) \mid Q - 1$ and $Q \mid 2^{nQ} - k$; or
  2. **$\mathcal{H}_{\mathrm{pair}}(k)$:** For every bound $B$, $\exists a, p, q$ ($p, q > B$ distinct odd primes) with $2^a \mid k$, $p \mid 2^{2^a q} - k$, and $q \mid 2^{2^a p} - k$.

## 2. Exact Barriers Established in Phases 2 & 3 (What CANNOT Work)
1. **Bounded-Support & Single-Prime Outside-Support:** `A_le_one_infinite_iff`, `finite_mem_A_of_primeFactors_sdiff_card_le_one` ($r=1$ outside $S \implies$ finite; $P_2^+(n) \to \infty$).
2. **Carmichael / Order-Aligned Outside-Support & Equal-Order:** `finite_mem_A_of_order_aligned_outside_support` proves finiteness whenever all odd primes $p \notin S$ satisfy $\operatorname{ord}_p(2) \mid Q_S(n) - 1$ (killing equal-order tuples and AGP-style $Q \equiv 1 \pmod{\operatorname{lcm}\operatorname{ord}_p(2)}$).
3. **Fixed-$L$ Prime Pools (Any Residue):** `finite_mem_A_of_bounded_order_exponent` proves finiteness whenever $\forall p \mid n$ odd, $\operatorname{ord}_p(2) \mid L$ (killing AGP subset-product constructions even at arbitrary residue $R \bmod L$).
4. **Linear Cyclotomic Period Bridges & NLW Linearity:** `finite_mem_A_of_linear_order_dvd` kills $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A n + B$ on $K_{\mathrm{remaining}}$, and $\operatorname{ord}_{2^{n-a}-u}(2) = \Omega(n^2/\log|u|)$ breaks Ngai–Lam–Wong linearity.
5. **Prime-Power Lifting Without Wieferich:** `odd_prime_pow_dvd_two_pow_mul_sub_iff` proves $p^e \mid 2^{M p^e} - k \iff p \mid 2^M - k \wedge p^e \mid k^{p-1} - 1$.
6. **Capelli & Exponential-Factor Algebraic Identities:** Proved incapable of forcing $n \mid 2^n - k$ for any $k \in K_{\mathrm{remaining}}$.

## 3. Residual Open Questions
1. **Unconditional Non-Aligned Two-Prime Infinitude ($A_{=2}(k)$):** Still open for generic $k \in K_{\mathrm{remaining}}$, for $k = 2^i$ with $\omega_o(i) \ge 2$ (e.g. $i = 15$), and for $k = -2^i$ ($i \ge 1$). Note Phase 3 resolved $A_{=2}(2^{2^s})$ for **all** $s \ge 0$ (`A_two_pow_two_pow_omegaO_eq_two`) and proved $\gcd(\operatorname{ord}_p(2), \operatorname{ord}_q(2)) \le 2^{i+1}$ and 2-adic descent emptiness (`two_adic_descent_neg_two_pow_empty`) for the remaining $\pm 2^i$ cases.
2. **Higher-Support Finiteness (`A3` for $r = 2$ outside $S$):** When $\operatorname{ord}_p(2) \nmid q^c - 1$ and $\operatorname{ord}_q(2) \nmid p^b - 1$, whether $\{n \in A(k) : \#(\operatorname{primeFactors}(n) \setminus S) \le 2\}$ is finite or infinite remains open (equivalent in difficulty to $A_{=2}(M\text{-shifted } k)$).
3. **Shifted-Exponential Bombieri–Vinogradov / Equidistribution:** Even GRH + Artin's conjecture does not imply simultaneous compatibility across all prime factors of $n \mid 2^n - k$; bridging this requires prime-factor equidistribution of $2^n - k$ across multiplicative-order residue classes.
