# Tracks 3 & 5: Direct CRT, Cyclotomic Polynomials, and Carmichael Approaches

## 1. Direct Squarefree CRT Formulation (`PROVED` characterization)
For squarefree odd $n = \prod_{j=1}^r p_j$ with $p_j \nmid k$ and $a_j = \operatorname{ord}_{p_j}(2)$:
- $n \in A(k)$ iff for every $j$:
  1. $k \in \langle 2 \rangle \pmod{p_j}$, with unique discrete log $r_j \in \{0, \dots, a_j - 1\}$ ($2^{r_j} \equiv k \pmod{p_j}$),
  2. $n \equiv 0 \pmod{p_j}$ and $n \equiv r_j \pmod{a_j}$.
- Pairwise CRT compatibility requires:
  - **(A)** $p_i \mid a_j \implies p_i \mid r_j$ ($i \neq j$),
  - **(B)** $\gcd(a_i, a_j) \mid r_i - r_j$ ($i \neq j$).
- **Zsigmondy/Bang Separation:** Choosing $p_j$ as primitive prime divisors of $2^{d_j} - 1$ for pairwise-coprime $d_j \neq 1, 6$ (with $p_i \nmid d_j$) eliminates compatibility obstructions (A) and (B), **but fails** to solve the construction for $k \notin \{2^i\}$ because:
  1. $k \in \langle 2 \rangle_{p_j}$ is not guaranteed by $\Phi_{d_j}(2)$ alone,
  2. the discrete logs $r_j$ are uncontrolled (whereas $r_j \equiv a \pmod{d_j}$ for $k = 2^a$),
  3. raw CRT solutions $n = n_0 + t M$ introduce extra prime factors $q \notin \{p_1, \dots, p_r\}$ which fail $q \mid 2^n - k$ (demonstrated explicitly for $k=4, d=[5,7,11,13]$, where `extras = {2, 3, 59}`).

## 2. Carmichael / Poulet-Type Ansatz (`REFUTED` for $k \neq 2^c$)
- Requiring $\lambda(n) \mid n - c$ for fixed $c \ge 0$ forces $2^n \equiv 2^c \pmod n$ (for odd $n$), hence $n \mid 2^c - k$. For $k \neq 2^c$, this allows only finitely many $n \le |2^c - k|$.
