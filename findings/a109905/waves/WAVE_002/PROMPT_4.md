# Project A109905 — Wave 2, Agent 4: Structured Families & Exact Divisor Rigidity

You are **Agent 4** in **Wave 2** (five parallel OpenCode Subquadratic agents) for Project A109905.

## Context (DO NOT repeat Wave 1!)
Wave 1 established and audited:
- Exact survivor class formula `(n / n.radical) * ∏_{odd p ∣ n} (p - 2)`.
- `lcm(Q ∪ {2}) > n` and `2 ∏_{q ∈ Q}(1 - 2/q) ≤ 1 - n/M`.
- Chebyshev/Bertrand bound on $M_n = \prod_k P_n(k)$ has margin `+0.2704 n` (inconclusive).
- **Audit correction from Wave 1:** Your R4 claimed *"every `P_n(k)` is `Q`-smooth"* — **FALSE** (counterexample: `n=30, Q={2,3,5,7}, P_30(12) = 217 = 7·31`, `31 ∉ Q`). The true statement is **`gcd(M, P_n(k)) > 1`** (at least one prime factor in `Q`, NOT all prime factors in `Q`).

## Strict Rules
- **NO brute-force search**, NO scanning integers to find $a(n) = 0$, NO Monte Carlo.
- Do NOT edit `ProofGen/`. Write ONLY to `findings/a109905/waves/WAVE_002/AGENT4.md`.
- Every claim must be proved or explicitly flagged `CANDIDATE` / `BARRIER`. Finish cleanly within ~6 minutes.

## Wave 2 Assignment: Structured Families, S-unit Rigidity & Simultaneous Small-$k$ Constraints
1. **Family $n = 2 \cdot 3^b$ (generalizing the known zeros $6 = 2 \cdot 3^1$ and $54 = 2 \cdot 3^3$!):**
   - Derive the exact reduced polynomial and survivor count:
     $k = 6j$ for $1 \le j \le (3^{b-1} - 1)/2$, giving $P_{2\cdot 3^b}(6j) = 36 j (3^{b-1} - j) + 1 = 3^{2b} + 1 - 9(3^{b-1} - 2j)^2$!
   - **Check the algebraic congruence & 2/3/5/7-adic structure of $3^{2b} + 1$ as a function of $b$!**
     - What is $9 \cdot 3^{2b-2} + 1 = 3^{2b} + 1$ modulo $5, 7, 11, 13, 17, 19$ as a function of $b$?
     - Prove exact **periodic Legendre symbol** rules for which primes $q$ can hit $P_{2 \cdot 3^b}(6j)$! (Notice $3^{2b} \equiv 1 \pmod 8$, so $3^{2b}+1 \equiv 2 \pmod 8$; modulo $5$, $3^{2b} \equiv (-1)^b \pmod 5$, so:
       - $b$ odd: $3^{2b} + 1 \equiv 0 \pmod 5$ — **WHOA!!** $5 \mid 3^{2b} + 1$ for ALL odd $b$! So $5$ kills ONLY **1** class ($j \equiv 3^{b-1}/2$ — wait: $3^{b-1}$ is odd, so $2j \equiv 3^{b-1} \pmod 5$, i.e. $j \equiv 3^{b-1} \cdot 3 \pmod 5$)!
       - $b$ even: $3^{2b} + 1 \equiv 2 \pmod 5$, a **quadratic non-residue** mod $5$! **SO FOR ALL EVEN $b$, $5 \nmid P_{2\cdot 3^b}(6j)$ FOR ALL $j$!!**)
     - Generalize this to **all primes $q$** via the multiplicative order of $9$ mod $q$!
   - Can a **constructive** algebraic proof show $a(2 \cdot 3^b) = 0$ for some $b > 3$, OR prove a sharp obstruction (e.g., density/parity/small-$j$ factorizations at $j = 1, 2, 3$: `P_{2·3^b}(6) = 36·3^{b-1} - 35 = 4·3^{b+1} - 35`!)?
   - Look at **`j = 1`**: $P_{2\cdot 3^b}(6) = 4 \cdot 3^{b+1} - 35$! Notice for $b=3$: $4 \cdot 81 - 35 = 289 = 17^2$!
2. **Simultaneous small-$k$ constraints (general $n$):**
   If $a(n) = 0$ and $n \ge 2c$, then ALL of:
   $$n,\; 2n - 3,\; 3n - 8,\; 4n - 15,\; \dots,\; c n - (c^2 - 1)$$
   are composite! (And for $6 \mid n$, all of $36j(m-j)+1$ for $1 \le j \le c$ — i.e., $36m - 35,\; 72m - 143,\; 108m - 323,\; \dots$ — are composite!)
   - **Check algebraic factorizations or covering obstructions** in the linear family $\{k n - (k^2 - 1) : 1 \le k \le c\}$!
   - Can we choose $n \bmod M$ via CRT so that EVERY $k n - (k^2 - 1)$ for $1 \le k \le c$ is divisible by a small prime $p_k < k n - (k^2-1)$? (YES — trivially for any fixed $c$ via CRT, since $\gcd(k, 1 - k^2) = 1$! Prove the exact **minimum modulus** $M(c)$ needed as a function of $c$, and check the **Chinese Remainder Theorem growth** of the smallest $n$ realizing a covering of $1 \le k \le c$!)
   - **Compare** with the **prime-free AP / Sierpiński / Erdős–Selfridge** problem: for $n = 6m$, `f_m(j) = 36j m - (36j^2 - 1)` for `1 ≤ j ≤ c`! Notice `gcd(36j, 36j^2 - 1) = 1`!
     - Prove whether **all** `j = 1, ..., c` can be killed simultaneously by a set of primes `Q` using CRT on `m`, and derive the exact growth of `|Q|` and `M(c)`!
3. **Repair & sharpen the S-unit / `gcd(M, P_n(k)) > 1` global reformulation (your corrected R4/R6):**
   - State accurately: `a(n) = 0` with prime set `Q` iff `lcm(Q ∪ {2}) > n` and `∀ k ∈ [1, ⌊n/2⌋], gcd(∏ Q, P_n(k)) > 1`.
   - Check whether **Sylvester–Schur / Bang / Zsigmondy / Pillai / Størmer** style theorems (about consecutive values or $P_n(k)$ having a **new** primitive prime divisor!) apply to `{P_n(k) : 1 ≤ k ≤ n/2}` — specifically: given that $P_n(k)$ is a **quadratic** sequence (not exponential), prove the exact **lcm / common-divisor** bound between distinct $P_n(k_1), P_n(k_2)$ using Agent 1's Bézout theorem (`P_bezout_int`)!
   - **TEST THIS:** For a prime $p$ dividing $P_n(k_1)$ and $P_n(k_2)$ ($1 \le k_1 < k_2 \le n/2$), we have $p \mid (k_2 - k_1)(n - k_1 - k_2)$! Since $1 \le k_2 - k_1 < n/2$ and $1 \le n - k_1 - k_2 < n$, **every** common prime factor of two distinct candidates $P_n(k_1), P_n(k_2)$ satisfies:
     $$\boxed{p < n!}$$
     **WHOA — WAIT A SECOND!!**
     Even sharper: if $p > n/2$, then $p$ CANNOT divide $k_2 - k_1$, so $p \mid (n - k_1 - k_2)$! Since $n - k_1 - k_2 < n$, at most **ONE** pair $(k_1, k_2)$ with $k_1 + k_2 = n - p$ can share $p$!
     And for $p \ge n$, **ALL** values $P_n(k)$ for $1 \le k \le \lfloor n/2 \rfloor$ are **pairwise coprime** at $p$ (no prime $p \ge n$ divides two distinct $P_n(k)$)!
     Prove this cleanly and derive the exact **prime-divisor multiplicity bound** across $\mathcal{S}_n$ — plus check its exact implication for `a(n) = 0`!
4. **Deliver Lean-ready theorem statements** (especially `pairwise_coprime_prime_ge_n` and the `2 * 3^b` congruence lemmas!).

Write `findings/a109905/waves/WAVE_002/AGENT4.md` and conclude with a 3-line summary.
