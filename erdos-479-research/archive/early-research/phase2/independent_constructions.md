# Phase 2 Track D: Independent Constructions & Conditional Reductions

**Status Summary:**
- **Generalized Non-Anchored Korselt Criterion:** `PROVED` (exact characterization for arbitrary $n = 2^a \prod p_j^{e_j}$).
- **Diophantine / Baker / Stewart Lower Bounds Insufficiency:** `PROVED` (structural explanation).
- **Unconditional Non-Adjoining Proof for Generic $k$:** `OPEN / OBSTRUCTED`.

---

## 1. Generalized Non-Anchored Korselt Criterion (`PROVED`)

Let $k \in \mathbb{Z} \setminus \{1\}$ and $n = 2^a \prod_{j=1}^r p_j^{e_j} > 0$ ($a \ge 0$, $p_j$ distinct odd primes, $e_j \ge 1$). Then $n \in A(k)$ if and only if all of the following hold simultaneously:
1. **2-adic condition:** $2^a \mid k$ (forced by $n \ge a$ and `two_pow_dvd_k_of_mem_A`).
2. **Prime avoidance:** For every $j$, $p_j \nmid k$ (`not_dvd_of_mem_A_of_odd_prime_dvd_k`).
3. **Subgroup membership & discrete-log system:** For every $j$, letting $d_j = \operatorname{ord}_{p_j^{e_j}}(2)$,
   $$k \in \langle 2 \rangle \subset (\mathbb{Z}/p_j^{e_j}\mathbb{Z})^\times \qquad\text{and}\qquad n \equiv \operatorname{ind}_2(k) \pmod{d_j},$$
   alongside the Euler valuation divisibility $p_j^{e_j} \mid k^{p_j - 1} - 1$.

### Crucial Contrast with Carmichael Numbers ($k = 1$)
- For $k = 1$, $\operatorname{ind}_2(1) \equiv 0 \pmod{d_j}$ identically. Note `A(1) = {1}` still blocks Carmichael-like solutions for $n \mid 2^n - 1$ because $p_{\min} \mid n$ forces $\operatorname{ord}_{p_{\min}}(2) = 1$.
- For Carmichael numbers themselves ($\forall p \mid n,\ p - 1 \mid n - 1$), Alford–Granville–Pomerance (1994) chooses primes $p_j$ with smooth $p_j - 1 \mid L$ and builds products $\prod p_j \equiv 1 \pmod L$, ensuring **every prime factor's target residue is uniform ($1 \pmod L$)**.
- For Erdős 479 ($k \neq 1$), each prime power $p_j^{e_j}$ brings its **own discrete logarithm** $r_j = \operatorname{ind}_2(k) \pmod{d_j}$, which varies unpredictably across $p_j$ and cannot be controlled by fixing a single smooth modulus $L$ alone.

---

## 2. Why Diophantine, Zsigmondy, and Baker–Wüstholz Bounds Do Not Suffice

1. **Stewart / Shorey–Tijdeman ($P^+(a b^n - c) \to \infty$):** Gives lower bounds on the largest prime factor of $2^n - k$, guaranteeing that *new large primes* divide $2^n - k$ as $n$ grows. It gives **zero** control over whether all prime factors of $n$ itself simultaneously divide $2^n - k$, or whether those new primes satisfy the discrete-log/order constraints needed to incorporate them into $n$.
2. **Baker's Theorem / Mahler's $p$-adic Theorem:** Yields lower bounds on $|2^n - k|$ or $v_p(2^n - k)$ upper bounds ($v_p(2^n - k) \ll \log n$). Upper bounds on $v_p(2^n - k)$ actually pull in the *same* direction as our Euler valuation barrier (`odd_prime_pow_dvd_k_pow_pred_sub_one`) and cannot force $n \mid 2^n - k$.
3. **Zsigmondy / Bang:** Controls primitive prime divisors of homogeneous binomials $a^N - b^N$. Outside $k = \pm 2^i$ (`2^n ∓ 2^i = 2^i(2^{n-i} ∓ 1)`), $2^n - k$ is an inhomogeneous shifted exponential with no homogeneous cyclotomic decomposition.

---

## 3. Aurifeuillean Independent Construction ($k = 2$, `FORMALIZED`)

Even without prime-adjoining from a seed $n$ or Dirichlet's theorem, algebraic factorization in $2^{2\ell} + 1 = L_\ell R_\ell$ ($\ell \ge 7$ prime, $L_\ell = 2^\ell - 2^{(\ell+1)/2} + 1$, $R_\ell = 2^\ell + 2^{(\ell+1)/2} + 1$) produces two distinct primes $p \mid L_\ell$, $q \mid R_\ell$ ($p, q \neq 5$) sharing the **exact same order** $\operatorname{ord}_p(2) = \operatorname{ord}_q(2) = 4\ell$, yielding $pq \in A(2)$ directly (`A_two_omegaO_eq_two_infinite`). Again, this relies essentially on the algebraic identity $2^{2\ell} + 1 = L_\ell R_\ell$ unavailable for $k \notin \{0, -1, \pm 2^i\}$.

---

## 4. Clean Conditional Formulation & Pitfall Audit (`CONJECTURED`)

While `nemotron-3.5-lightning-free` ([wave1b_agent5_independent_constructions.md](../../agent_outputs/phase2/wave1b_agent5_independent_constructions.md)) proposed an Artin-type equidistribution hypothesis $H_{479}$ for discrete logs $r_p = \operatorname{ind}_2(k) \pmod{\operatorname{ord}_p(2)}$, an **adversarial audit** immediately flagged a fatal flaw in naive CRT instantiation: choosing a product $N$ in a residue class modulo $\prod d_j$ only avoids introducing *unchecked* extra prime factors if $N$ itself is restricted to **only** the chosen primes $\{p_1, \dots, p_m\}$.

A **corrected, gap-free conditional hypothesis** that genuinely implies $A(k)$ is infinite (via `adjoin_prime_of_dvd`) is:
> **Hypothesis $\mathcal{H}_{\text{adjoin}}(k)$:** For every $n \in A(k)$, there exists an integer $Q > 1$ with $\gcd(n, Q) = 1$ such that $n Q \in A(k)$ (equivalently, satisfying `adjoin_coprime_iff`: $k^Q \equiv k \pmod n$ and $Q \mid 2^{n Q} - k$, which includes single primes $Q = p$ via `adjoin_prime_of_dvd` when available as well as multi-prime jumps $Q = p_1 p_2$ needed when single-prime adjoining fails as at $n = 4 \in A(12)$ or $n = 2 \in A(6)$).

Starting from `exists_gt_one_mem_A` ($|A(k)| \ge 2$), $\mathcal{H}_{\text{adjoin}}(k)$ produces an infinite chain $n_0 < n_1 < n_2 < \cdots$ in $A(k)$, **without** any hidden prime-factor leakage — making exact the precise remaining unproved step.
