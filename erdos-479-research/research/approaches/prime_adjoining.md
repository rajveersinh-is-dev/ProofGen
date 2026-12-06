# Track 1: Prime-Adjoining Strategy

## 1. General Coprime & Prime-Adjoining Lemmas (`PROVED` & `FORMALIZED`)

- **Theorem (`adjoin_coprime_of_dvd`):** Suppose $n \in A(k)$, $m \ge 1$, $\gcd(n, m) = 1$, $m \mid 2^{nm} - k$, and $k^m \equiv k \pmod n$. Then $nm \in A(k)$.
- **Theorem (`adjoin_prime_of_dvd`):** Suppose $n \in A(k)$, $p$ is prime, $p \nmid n$, $p \mid 2^n - k$, and $k^p \equiv k \pmod n$. Then $np \in A(k)$.
  - Note: Does **not** require $\gcd(k, n) = 1$. Since $p$ is odd (or $p = 2$, in which case $2 \nmid n$ forces $2^n \equiv k \pmod 2 \implies k$ even $\implies 2^{2n} \equiv 0 \equiv k \pmod 2$), Fermat's Little Theorem gives $2^{np} \equiv 2^n \equiv k \pmod p$, while $2^{np} = (2^n)^p \equiv k^p \equiv k \pmod n$.
- **Order Criterion (`pow_modEq_self_of_orderOf_dvd`):** If $\operatorname{ord}_n(k) \mid p - 1$ (e.g., when $\gcd(k, n) = 1$ and $k^{p-1} \equiv 1 \pmod n$), then $k^p \equiv k \pmod n$.

## 2. Why This Closes $k = -2^i$ and Blocks General $k$

- For $k = -2^i$ ($i \ge 1$), $2^n - k = 2^i(2^{n-i} + 1)$. Applying Bang's theorem to $2^{2(n-i)} - 1$ yields a prime $p$ with $\operatorname{ord}_p(2) = 2(n-i)$, which simultaneously satisfies $p \mid 2^n + 2^i$ and $2(n-i) \mid p - 1$ (covering $\operatorname{ord}_{\text{odd}(n)}(2)$).
- For $k \notin \{0, -1, 2^i, -2^i\}$, $2^n - k$ is a non-binomial shifted exponential. Computational tests (`explore_patterns.py`) show immediate dead-ends even at small seeds (e.g. $k=5, n=3 \implies 2^3-5=3$; $k=9, n=7 \implies 2^7-9=7\cdot 17$ with $17 \not\equiv 1 \pmod 3$). Unconditionally guaranteeing a prime factor $p \mid 2^n - k$ in a prescribed residue class mod $\lambda(n)$ is an open problem.
