# Phase 6 — Track A: Operation Lifting Dichotomy & Collapse

## 1. Phase 5 Baseline Statement
In Phase 5 (`ProofGen/Erdos479/OrderLiftingAndShift.lean`), the Prime-Order vs. Prime-Power Lifting Dichotomy was formalized as:
`infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes`:
For $k \notin \{-1, 0, 1\}$, if `(A k).Infinite`, then either:
1. $\forall B,\, \exists n \in A(k),\, B < X(n)$, where $X(n) = \Lambda(n) / \gcd(\Lambda(n), n)$ (`outsideOrderIndex n`) and $\Lambda(n) = \mathrm{lcm}_{p \mid n_{\mathrm{odd}}} \mathrm{ord}_p(2)$ (`oddPrimeOrderLcm n`); or
2. Infinitely many primes $p \in W_k^*$ (`wieferichOrderPrimes k`, meaning $p$ odd prime, $p \nmid k$, $p^2 \mid k^{\mathrm{ord}_p(k)} - 1$) satisfy $\exists n \in A(k),\, p^2 \mid n$.

## 2. Phase 6 Exact Algebraic Collapse (`ProofGen/Erdos479/Phase6LiftingDichotomy.lean`)
In Phase 6 Cycle 1, `W1_Tinsel_TrackA_Dichotomy` identified and Antigravity independently proved and formalized the **exact equality** linking $\mathrm{ord}_{n_{\mathrm{odd}}}(k)$ to $X(n)$:

1. **Order-GCD Divisibility Identity (`lcm_div_gcd_eq`)**:
   For finite $s$, $n \ne 0$, and $a_i \ne 0$ for $i \in s$,
   $$\mathrm{lcm}_{i \in s} \frac{a_i}{\gcd(a_i, n)} = \frac{\mathrm{lcm}_{i \in s} a_i}{\gcd(\mathrm{lcm}_{i \in s} a_i, n)}.$$
   Proved prime-by-prime via `Nat.factorization` using $\max(x_i - \min(x_i, y)) = \max(x_i) - \min(\max(x_i), y)$.

2. **Exact Odd-Part Order Law (`orderOf_k_mod_oddPart_eq_outsideOrderIndex`)**:
   For **every** $n \in A(k)$, since for every odd prime $p \mid n$ (`orderOf_k_prime_pow_eq_of_mem_A` and `orderOf_k_mod_prime_of_mem_A`),
   $$\mathrm{ord}_{p^{v_p(n)}}(k) = \mathrm{ord}_p(k) = \frac{\mathrm{ord}_p(2)}{\gcd(\mathrm{ord}_p(2), n)},$$
   applying CRT across pairwise coprime prime powers dividing $n_{\mathrm{odd}}$ and `lcm_div_gcd_eq` gives unconditionally:
   $$\mathrm{ord}_{n_{\mathrm{odd}}}(k) = X(n).$$

3. **Immediate Divisibility Consequence (`oddPart_dvd_k_pow_outsideOrderIndex_sub_one`)**:
   $$\forall n \in A(k),\quad n_{\mathrm{odd}} \mid k^{X(n)} - 1.$$

4. **Elimination of `wieferichOrderPrimes` (`finite_mem_A_of_outsideOrderIndex_le`, `infinite_A_iff_unbounded_outsideOrderIndex`)**:
   Since $2^{v_2(n)} \mid k$ when $k \ne 0$ and $n_{\mathrm{odd}} \mid k^{X(n)} - 1$ when $k \notin \{-1, 0, 1\}$, bounding $X(n) \le B$ traps $n \le |k| \cdot \prod_{1 \le e \le B} |k^e - 1|$ into a **finite set**:
   - `finite_mem_A_of_outsideOrderIndex_le`: for $k \notin \{-1, 0, 1\}$ and every $B$, $\{n \in A(k) \mid X(n) \le B\}$ is finite.
   - `infinite_A_iff_unbounded_outsideOrderIndex`:
     $$(A(k)).\mathrm{Infinite} \iff \forall B,\, \exists n \in A(k),\, B < X(n).$$
   Thus the second disjunct of Phase 5's lifting dichotomy (`wieferichOrderPrimes k`) is **strictly redundant**.

## 3. Exact Edge Cases & Counterexamples
- **$k = 0$ and $k = -1$ Counterexamples**:
  - For $k = 0$, $n = 2^a \in A(0)$ has $n_{\mathrm{odd}} = 1$, so $X(2^a) = 1$ for infinitely many $n$.
  - For $k = -1$, $n = 3^a \in A(-1)$ (`A_neg_one_omegaO_eq_infinite`) has $n_{\mathrm{odd}} = 3^a$, $\mathrm{ord}_{3^a}(2) = 2 \cdot 3^{a-1}$, and $\gcd(2 \cdot 3^{a-1}, 3^a) = 3^{a-1}$, giving $X(3^a) = 2$ for infinitely many $n$.
  Thus `hk0 : k ≠ 0`, `hk1 : k ≠ 1`, `hkm1 : k ≠ -1` are all sharp.
- **Wieferich-Order Prime Non-Membership Witness (`wieferichOrderPrimes_487_mem_and_not_dvd_mem_A_ten`)**:
  For $k = 10$ and $p = 487$: $\mathrm{ord}_{487}(10) = 486$ and $487^2 \mid 10^{486} - 1$, so $487 \in W_{10}^*$, yet $\mathrm{ord}_{487}(2) = 243$ while $10^{243} \equiv -1 \pmod{487}$, so $10 \notin \langle 2 \rangle \pmod{487}$ and **no** $n \in A(10)$ is divisible by $487$. Computational probing (`cycle1_dichotomy_profiles.json` and `cycle4_verify.json`) confirmed $487 \in W_{10}^*$ and non-membership in $\langle 2 \rangle$.

## 4. Exact Prime-Power Lifting, Exponent Caps & Parity Sieve
- **Exact LTE Order Formula (`orderOf_two_mod_prime_pow`)**:
  For odd prime $p$ and $e \ge 1$, $\mathrm{ord}_{p^e}(2) = \mathrm{ord}_p(2) \cdot p^{e - v_p(2^{\mathrm{ord}_p(2)} - 1)}$ (Wait: Lean uses $e - v_p(2^{\mathrm{ord}_p(2)} - 1)$ with truncated `Nat` subtraction, matching `e ≤ β` when $e$ doesn't lift and $\beta + t$ when lifting).
- **Single-Prime Exponent Cap (`single_prime_exponent_le_factorization`)**:
  For $k \notin \{-1, 1\}$, odd $q^e \mid n \in A(k)$, $q \nmid k$ and $e \le v_q(k^{\mathrm{ord}_q(k)} - 1)$.
- **2-Adic Order-Parity Sieve (`odd_prime_not_dvd_mem_A_of_v2_ord_ne`)**:
  If $k$ is odd and $v_2(\mathrm{ord}_p(k)) > v_2(\mathrm{ord}_p(2))$ (equivalently `v_2(ord_p(k)) ≠ v_2(ord_p(2))` since $\mathrm{ord}_p(k) \mid \mathrm{ord}_p(2)$ whenever $p \mid n \in A(k)$), then $p \nmid n$ for all $n \in A(k)$.
- **Prime-Power Parameter `X(n)` Formula (`prime_pow_outsideOrderIndex_eq`)**:
  For prime $\ell$, $a \ge 1$, $n \in A(\ell^a)$:
  $$X(n) = \frac{\mathrm{lcm}_{q \mid n_{\mathrm{odd}}} \mathrm{ord}_q(\ell)}{\gcd(\mathrm{lcm}_{q \mid n_{\mathrm{odd}}} \mathrm{ord}_q(\ell), a)}.$$

## 5. Computational Evidence & Remaining Obstruction
- `cycle1_dichotomy_profiles.json` computed $(\Lambda(n), X(n), U(n), \mathrm{ord}_{n_{\mathrm{odd}}}(k))$ across $A(k) \cap [2, 2 \cdot 10^5]$, verifying $\mathrm{ord}_{n_{\mathrm{odd}}}(k) = X(n)$ without exception and verifying `(Λ/gcd, orderOf)` agreement.
- **Open Direction**: While `(A(k)).Infinite ↔ ∀ B, ∃ n ∈ A(k), B < X(n)` eliminates `W_k^*` and sharpens the necessary condition, proving unconditionally that $X(n)$ actually reaches arbitrarily large values in $A(k)$ for fixed $k \in K_{\mathrm{remaining}}$ remains **OPEN** (`erdos_479` cannot yet convert unbounded prime supply outside $A(k)$ into unbounded $X(n)$ inside $A(k)$).
