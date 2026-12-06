# Open Questions and Exact Mathematical Bottlenecks — Erdős Problem 479

## 1. Primary Open Problem
- **Erdős Problem 479 (`C-001`):** Prove or disprove that $A(k) = \{n \ge 1 : n \mid 2^n - k\}$ is infinite for every fixed integer $k \notin \{0, -1, 2^i, -2^i : i \ge 1\} \cup \{1\}$.
- Simplest open odd case: $k = 3$ (smallest known $n > 1$ is $4700063497 = 19 \cdot 47 \cdot 5263229$), $k = -3$, $k = 5$.
- Simplest open even case: $k = 6$ (smallest $n > 2$ is $10669 = 47 \cdot 227$).

## 2. Specific Technical Bottlenecks Isolated by This Research
1. **Prime-adjoining residue-class bottleneck:** Given $n \in A(k)$, prove unconditionally that $2^n - k$ (or an iterated composite step $2^{nm} - k$) contains a prime factor $p \nmid n$ satisfying $k^p \equiv k \pmod n$ (or that at least one branch in a multi-prime / non-anchored extension survives infinitely often).
2. **Discrete-log Korselt bottleneck:** Construct infinitely many squarefree $n = \prod_{j=1}^r p_j$ where $k \in \langle 2 \rangle_{p_j}$ and $n/p_j \equiv \operatorname{ind}_2(k) \pmod{\operatorname{ord}_{p_j}(2)}$ simultaneously without introducing uncontrolled extra prime factors.
3. **Non-triviality beyond $n = 2$ or $p \mid k - 2$:** Prove unconditionally that $|A(k)| \ge 3$ for all $k \neq 1$ (e.g., for $k = 3$, infinitely many or even a second solution $> 1$ proved without brute-force search — note $k = 3$ already has $4700063497$, and $A(3)$ in OEIS `A050259` has multiple computed terms, while $k = 2^a + 2$ has $n = 2$ only elementarily).
4. **Kalmynin-style counting lower bounds for $k = -2^i$ ($i \ge 1$) and $k = 2^i$ ($i \ge 2$):** Our `NegTwoPow.lean` and `SpecialCases.lean` establish infinitude; quantitative counting lower bounds remain interesting secondary problems.
