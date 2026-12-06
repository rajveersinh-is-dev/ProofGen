# Open Questions and Exact Mathematical Bottlenecks — Erdős Problem 479

## 1. Primary Open Problem
- **Erdős Problem 479 (`C-001`):** Prove or disprove that $A(k) = \{n \ge 1 : n \mid 2^n - k\}$ is infinite for every fixed integer $k \notin \{0, -1, 2^i, -2^i : i \ge 1\} \cup \{1\}$.
- Representative open cases in $[1, 10^7]$ (`phase2_results/deep_scan_10m.json`):
  - $k = 3$: only $\{1\}$ below $10^7$ (smallest known $n > 1$ is $4700063497 = 19 \cdot 47 \cdot 5263229$ with $\omega_o = 3$).
  - $k = 5$: $\{1, 3, 19147\}$ ($19147 = 41 \cdot 467$).
  - $k = 6$: $\{1, 2, 10669, 6611474\}$ ($6611474 = 2 \cdot 211 \cdot 15667$, reached in the $10^7$ scan; recorded in OEIS `A128122`).
  - $k = 9$: $\{1, 7, 2228071\}$ ($2228071 = 17 \cdot 131063$, reached in the $10^7$ scan; recorded in OEIS `A051447`).
  - $k = -3$: $\{1, 5, 917, 3223, 62911, 326329, 395819\}$ (all 5 composites have $\omega_o = 2$).

## 2. Structural Landscape Established in Phase 2
1. **Complete $\omega_o(n) \le 1$ boundary (`A_le_one_infinite_iff`):** Infinitude holds *if and only if* $k \in \{0, -1\} \cup \{2^{2^a} : a \ge 0\}$.
2. **Exact Two-Prime-Growth threshold (`two_primes_gt_of_infinite_subset_A`):** For **every** $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$, any infinite subset $T \subseteq A(k)$ must have unbounded second-largest prime factor $P_2^+(n) \to \infty$ (ruling out any bounded cofactor + prime-power family $M q^c$ with $\operatorname{primeFactors}(M) \subseteq S$).

## 3. Active Phase 2 Open Questions
1. **Two-Odd-Prime Infinitude/Finiteness for Open $k$ (`H-P2-8`):** Determine whether $A_{=2}(k) = \{2^a p^b q^c \in A(k) : p < q \text{ odd}\}$ is infinite or finite for generic $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$ (specifically for $k = -3, 5, 6, 12$, or even $k = -2^i$). Bounding $\min(p, q)$ gives finiteness (`C-022`), leaving the regime $p, q \to \infty$ coupled through $p \mid 2^{2^a q^c} - k$ and $q \mid 2^{2^a p^b} - k$.
2. **Multi-Prime Adjoining Existence Bottleneck ($\mathcal{H}_{\text{adjoin}}(k)$):** Given any $n \in A(k)$ ($k \notin \{0, -1, \pm 2^i\}$), prove unconditionally that there exists a nontrivial coprime multiplier $Q > 1$ ($\gcd(n, Q) = 1$) such that $n Q \in A(k)$ (i.e., satisfying `adjoin_coprime_iff` or `adjoin_squarefree_finset_iff` — note single primes $p$ fail at $n = 4 \in A(12)$ and $n = 2 \in A(6)$, so composite $Q$ must be allowed!).
3. **Stronger Non-Triviality ($|A(k)| \ge 3$):** Prove unconditionally that every $k \neq 1$ admits at least two solutions $n > 1$ in $A(k)$ (avoiding brute-force witnesses at $k = 3$ or $k = 2^a + 2$).
4. **Infinite Families at $\omega_o(n) = 2$ for $k = 2^i$ with $\omega_o(i) \ge 2$:** Resolved when $\omega_o(i) = 0$ (for $k = 2$ via Aurifeuillean factorization) and $\omega_o(i) = 1$ (via $n = i q$); open for general $i = 4 = 2^2$ (`A_{=2}(4)`) or $\omega_o(i) \ge 2$.
5. **Quantitative Counting Lower Bounds:** Obtain Kalmynin-style lower bounds for $A(-2^i)$ ($i \ge 1$) and $A(2^i)$ ($i \ge 2$).
