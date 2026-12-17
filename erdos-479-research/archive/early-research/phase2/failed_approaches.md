# Phase 2 Failed Approaches, Refuted Claims, and Subtle Pitfalls

In strict compliance with the **Honest Failure Protocol**, every refuted conjecture, buggy heuristic deduction, and subtle boundary failure uncovered in Phase 2 is preserved below.

---

## 1. Naive Finiteness Extension to $\omega_o(n) \le 2$ (`REFUTED`)
- **Hypothesis:** Since $A_{\le 1}(k)$ is finite outside $\{0, -1, 2^{2^a}\}$, one might expect $A_{\le 2}(k)$ to behave similarly cleanly.
- **Refutations:**
  1. For $k = -1$: $n = 3^m \cdot 19 \in A(-1)$ for all $m \ge 2$ (`A_neg_one_omegaO_eq_infinite` for $r = 2$; in fact $A_{=r}(-1)$ is infinite for **all** $r \ge 1$!).
  2. For $k = 2^{2^s p^e}$ (e.g. $k = 8 = 2^3$, $k = 32 = 2^5$, $k = 512 = 2^9$): $A_{\le 1}(k)$ IS finite, yet $A_{=2}(k)$ is **infinite** (`A_two_pow_mul_odd_prime_pow_omegaO_eq_two`).
  3. For $k = 2$: $A_{=2}(2)$ is infinite via Aurifeuillean pairs $pq \mid 2^{2\ell} + 1$ (`A_two_omegaO_eq_two_infinite`).
  4. For generic $k \notin \{0, -1\} \cup \{2^i\}$: even when finiteness holds with $\min(p, q) \le X$ (`finite_mem_A_of_primeFactors_sdiff_card_le_one`), random-residue heuristics ($\sum_{p \le X} \frac{\log p}{p} \to \infty$) suggest $A_{=2}(k)$ may actually be *infinite* rather than finite!

## 2. Boundary Failures in Aurifeuillean $\ell \ge 7$ Construction (`REFUTED` for $\ell = 3, 5$)
- **Claim tested:** "For every odd prime $\ell$, $L_\ell$ and $R_\ell$ in $2^{2\ell} + 1 = L_\ell R_\ell$ each yield a prime factor $\neq 5$."
- **Counterexamples at $\ell = 3$ and $\ell = 5$:**
  - At $\ell = 3$: $L_3 = 2^3 - 2^2 + 1 = 5$, leaving **no** prime factor $\neq 5$ in $L_3$! ($2^6 + 1 = 65 = 5 \cdot 13$.)
  - At $\ell = 5$: $v_5(4^5 + 1) = v_5(5) + v_5(5) = 2$ (LTE exception when $5 \mid \ell$!), giving $L_5 = 25 = 5^2$, again having **no** prime factor $\neq 5$!
- **Resolution:** Restricting to primes $\ell \ge 7$ guarantees $5 \nmid \ell \implies v_5(2^{2\ell} + 1) = 1$ and $L_\ell > 5$, proven cleanly in `not_dvd_25_two_pow_two_mul_add_one`.

## 3. Alekseyev Shift Identity at $c = 1, r \ge 1$ (`REFUTED` without boundary guard)
- **Claim tested:** "$n \in A(c) \implies 2^r(2^n - 1) \in A(2^{2^r(c-1)})$ for all $c \ge 1, r \ge 0$."
- **Counterexample:** For $c = 1, n = 1, r = 1$: $1 \in A(1)$, $m = 2^1(2^1 - 1) = 2$, $2^{2^1(1-1)} = 2^0 = 1$, yet $2 \nmid 2^2 - 1 = 3$!
- **Resolution:** Adding `2 ≤ c ∨ r = 0` (`alekseyev_map_mem_A`) makes the theorem exact and valid even when $c > 2^n$ (handled via `(ZMod M)ˣ`).

## 4. Alekseyev $3^m \cdot 19 \in A(-1)$ at $m = 1$ (`REFUTED` at $m = 1$)
- **Check:** For $m = 1$, $3^1 \cdot 19 = 57 \notin A(-1)$ because $2^{57} + 1 \equiv 2^3 + 1 = 9 \not\equiv 0 \pmod{19}$.
- **Resolution:** Requires $m \ge 2$ (`3^2 \mid 3^m` so $2^{3^m} + 1$ is divisible by $2^9 + 1 = 513 = 27 \cdot 19$).

## 5. Naive CRT Product Instantiation Under Discrete-Log Equidistribution (`REFUTED`)
- **Flaw identified in Agent 5 draft (`wave1b_agent5_independent_constructions.md`, §3.2):** After selecting primes $p_1, \dots, p_m$ with coprime orders $d_j = \operatorname{ord}_{p_j}(2)$ and a CRT residue class $N \equiv r_{p_j} \pmod{d_j}$, one **cannot** simply pick an integer $N$ in that residue class whose prime factors remain inside $\{p_1, \dots, p_m\}$ (by `finite_mem_A_of_primeFactors_subset`, only finitely many elements of $A(k)$ can use primes in $\{p_1, \dots, p_m\}$, and arbitrary arithmetic progressions introduce new prime factors $q \notin \{p_j\}$!).
- **Resolution:** Conditional reductions must instead place primes inside an existing `adjoin_prime_of_dvd` / `adjoin_coprime_iff` step (`H_{adjoin}(k)`), avoiding uncontrolled prime-factor leakage.

## 6. Linear Coupled Invariants $(an + b) \mid 2^n - d$ for $k \notin \{0, -1, \pm 2^i\}$ (`FAILED`)
- **Experiments (`flint-40b-free` + Phase 2 scans):** While isolated 2–3 term coincidences occur for small $n \le 80$ (e.g., $(8n + 24) \mid 2^n - 32$ for $n \in \{5, 9, 11, 17, 57\}$), no linear auxiliary divisor $(a n + b) \mid 2^n - d$ closes algebraically under $n \mapsto 2^n - k$ outside $k \in \{-2, 2\}$.
