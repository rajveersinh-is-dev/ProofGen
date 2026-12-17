# Phase 2 Research Hypotheses Register

Each hypothesis tested in Phase 2 is recorded below with its **current verified status** and supporting evidence.

| ID | Hypothesis | Phase 2 Outcome | Exact Reference |
|---|---|---|---|
| **H-P2-1** | $A_{\le 1}(k) = \{n \in A(k) : \omega_o(n) \le 1\}$ is infinite iff $k \in \{0, -1\} \cup \{2^{2^a} : a \ge 0\}$. | `FORMALIZED` & `PROVED` | `A_le_one_infinite_iff` (`BoundedSupport.lean`) |
| **H-P2-2** | $A_{\le 1}(-1) = \{3^m : m \in \mathbb{N}\}$ (no odd prime $p \neq 3$ appears alone in $A(-1)$). | `FORMALIZED` & `PROVED` | `mem_A_neg_one_omegaO_le_one_iff` (`BoundedSupport.lean`) |
| **H-P2-3** | For $k = -1$ and **every** $r \ge 1$, $\{n \in A(-1) : \omega_o(n) = r\}$ is infinite. | `FORMALIZED` & `PROVED` | `A_neg_one_omegaO_eq_infinite` (`BoundedSupport.lean`) |
| **H-P2-4** | Naive extension of Track A1 ("$A_{\le 2}(k)$ is finite outside $\{0, -1\} \cup \{2^{2^a}\}$") holds for all $k$. | `REFUTED` | Disproved by $k = -1$ (`A_neg_one_omegaO_eq_infinite`), $k = 2^{2^s p^e}$ (`A_two_pow_mul_odd_prime_pow_omegaO_eq_two`), and $k = 2$ (`A_two_omegaO_eq_two_infinite`). |
| **H-P2-5** | For $k = 2$, infinitely many 2-odd-prime solutions $pq \in A(2)$ arise elementarily from Aurifeuillean factors $L_\ell R_\ell = 2^{2\ell} + 1$ ($\ell \ge 7$ prime). | `FORMALIZED` & `PROVED` | `A_two_omegaO_eq_two_infinite` (`BoundedSupport.lean`) |
| **H-P2-6** | For $k \notin \{0, -1\} \cup \{2^i : i \ge 0\}$ and any finite set $S$, $\{n \in A(k) : \#(\operatorname{primeFactors}(n) \setminus S) \le 1\}$ is finite (even with arbitrary prime powers $q^c$ outside $S$). | `FORMALIZED` & `PROVED` | `finite_mem_A_of_primeFactors_sdiff_card_le_one` (`BoundedSupport.lean`) |
| **H-P2-7** | For every $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$, every infinite subset $T \subseteq A(k)$ has unbounded second-largest prime factor $P_2^+(n) \to \infty$. | `FORMALIZED` & `PROVED` | `two_primes_gt_of_infinite_subset_A` (`BoundedSupport.lean`) |
| **H-P2-8** | For generic $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$, $A_{=2}(k)$ is finite. | `OPEN` (and `HEURISTIC`-disfavored) | Bounded $\min(p, q)$ is finite by H-P2-6, while heuristic $\sum_{p \le X} \frac{\log p}{p}$ diverges; up to $10^7$, $k=-4$ has 12 and $k=-3$ has 5 such solutions. |
| **H-P2-9** | Multi-prime adjoining $n \mapsto n Q$ can bypass single-prime adjoining dead ends where $2^n - k$ lacks admissible primes. | `FORMALIZED` & `PROVED` | `adjoin_squarefree_finset_iff`, `bypass_ten_witness`, `bypass_twelve_witness` (`MultiPrime.lean`). |
| **H-P2-10** | Alekseyev's shift identity holds for all $c \ge 1$ and all $r \ge 0$. | `REFUTED` at $c=1, r \ge 1$; `FORMALIZED` for $c \ge 2 \vee r = 0$ | `2^r ∤ 2^(2^r) - 1` when $r \ge 1$; fixed in `alekseyev_map_mem_A` (`Recurrences.lean`). |
| **H-P2-11** | Coupled invariants or Bang/Dirichlet lifts resolve at least one new infinite family $k = c \cdot 2^i$ ($|c| \ge 3$ odd). | `OPEN / OBSTRUCTED` | Fixed-cofactor $Mp$ ruled out; non-binomial $2^{n-i} - c$ blocks Bang/Zsigmondy. |
