# Phase 2 Track C: Generalized Recurrences & Special-Case Architecture

**Status Summary:**
- **Ngai–Lam–Wong Coupled Invariant Step ($k = -2$):** `FORMALIZED` & `PROVED` (`ngai_lam_wong_step` in `ProofGen/Erdos479/Recurrences.lean`).
- **Alekseyev Shift Identity (Boundary-Corrected):** `FORMALIZED` & `PROVED` (`alekseyev_map_mem_A` in `ProofGen/Erdos479/Recurrences.lean`).
- **Structural Exclusion of Linear / Fixed-Cofactor / Coupled Generalizations Beyond $\{0, -1, \pm 2^i\}$:** `PROVED` (partial barrier) / `OPEN` for exotic non-algebraic recurrences.

---

## 1. Structural Dissection of All Known Infinite Regimes

| Case | Seed | Construction / Map | Preserved Invariant | Prime / Lifting Theorem | Why Infinitude Holds |
|---|---|---|---|---|---|
| $k = 0$ | $2$ | $n \mapsto 2n$ | $n = 2^m$ ($m \ge 1$) | $m \le 2^m$ | Explicit unbounded power of $2$ |
| $k = 2$ (primes) | $3$ | all odd primes $p$ | $p$ prime | Euclid's theorem | Infinitely many primes |
| $k = 2$ (Alekseyev) | $3$ | $n \mapsto 2^n - 1$ | $n \in A(2)$ | Pure algebraic identity | Strictly increasing |
| $k = -1$ (Novák) | $3$ | $n \mapsto 3n$ | $3^{m+1} \mid 2^{3^m} + 1$ | LTE / cube factorization | Explicit $3^m \to \infty$ |
| $k = -2$ (Excalibur) | $2$ | $n \mapsto 2^n + 2$ | $n$ even, $n \mid 2^n + 2$, $n - 1 \mid 2^n + 1$ | Odd-power $a^t + 1$ factorizations | Strict growth $2^n + 2 > n$ |
| $k = 2^i$ ($i \ge 1$) | $i$ | $n = ip$ | $p \equiv 1 \pmod{\operatorname{ord}_m(2)}$ ($m = \text{odd}(i)$) | Mathlib `exists_prime_gt_modEq_one` (elementary cyclotomic) | Arbitrarily large primes $\equiv 1 \pmod d$ |
| $k = -2^i$ ($i \ge 1$) | $2^i$ | $n \mapsto np$ | $n \mid 2^n + 2^i$, $2i \le n$, $n \neq i + 3$ | Bang's theorem on $\Phi_{2(n-i)}(2)$ | $p \ge 3 \implies np \ge 3n > n$ |

---

## 2. Formalized Track C Theorems (`Recurrences.lean`)

1. **`ngai_lam_wong_step` ($k = -2$):**
   We isolated and proved in Lean 4 that whenever $n \ge 2$ is even, $n \in A(-2)$, and $(n - 1) \mid 2^n + 1$, the single iterate $m = 2^n + 2$ preserves all three conditions and satisfies $m > n$. Computational checks (`n = 946 ∈ A(-2)`) already proved that the coupled condition $(n - 1) \mid 2^n + 1$ is strictly necessary for $n \mapsto 2^n + 2$ to stay in $A(-2)$.
2. **`alekseyev_map_mem_A` (Boundary-Exact):**
   For every $c \ge 1$ and $r \ge 0$ satisfying $c \ge 2 \vee r = 0$, if $n \in A(c)$ then
   $$2^r(2^n - 1) \in A\bigl(2^{2^r(c - 1)}\bigr).$$
   - **Adversarial boundary correction:** Checking $c = 1, r \ge 1$ reveals that $2^r \mid 2^{2^r} - 1$ **fails** because $2^{2^r} - 1$ is odd; thus $c \ge 2 \vee r = 0$ is sharp.
   - **Unit-group handling:** Our Lean proof uses $( \mathbb{Z} / (2^n - 1)\mathbb{Z} )^\times$ so it holds uniformly even when $c > 2^n$ (where $2^n - c < 0$).
   - **Why Alekseyev produces nothing new:** Whenever $c \ge 2$, the target $2^{2^r(c-1)}$ is a positive power of $2$, already resolved by `erdos_479_two_pow`.

---

## 3. Why Known Generalizations Collapse Back to $\{0, -1, \pm 2^i\}$

1. **Fixed-cofactor ansatz $n = M p$ ($k = c \cdot 2^i$, $|c| \ge 3$):** `finite_fixed_cofactor_prime_of_not_two_pow` rules this out unconditionally for every $k \neq 2^i$.
2. **Prime-power lifting $n = M p^m$ ($k \notin \{-1, 0, 1\}$):** `finite_mem_A_of_primeFactors_subset` rules this out unconditionally.
3. **Bang/Zsigmondy scaling $n \mapsto np$ for $k = c \cdot 2^i$ ($|c| \ge 3$):**
   - For $k = \pm 2^i$, factoring out $2^i$ reduces $2^n - k$ to the pure binomial $2^{n-i} \mp 1$, so Bang/Zsigmondy controls $\operatorname{ord}_p(2)$ without needing a discrete-log match for $c$, AND $(-1)^p = -1$ automatically matches signs mod odd divisors of $n$.
   - For $|c| \ge 3$ odd, $2^n - c \cdot 2^i = 2^i(2^{n-i} - c)$ is **not** a binomial difference $a^N \pm b^N$, and adjoining $p$ additionally demands $c^{p-1} \equiv 1 \pmod{\operatorname{odd}(n)}$, which Zsigmondy/Bang cannot enforce.
4. **Linear coupled invariants $m = 2^n - k$ with $(a n + b) \mid 2^n - d$:**
   Wait: for $m = 2^n - k$ to replicate Ngai–Lam–Wong ($m \mid 2^m - k$), substituting $2^n - k = 2(2^{n-1} - k/2)$ only aligns algebraically with $2^{m-1}$ when $m - 1$ is a forced odd multiple of $n - 1$ AND $(k, -k/2)$ collapses to $\pm 1$. Computational searches over $a, b \in [1, 30]$, $d \in [-60, 60]$ found no multi-step invariant chain persisting across $A(k)$ for $k \notin \{0, -1, \pm 2^i\}$.
