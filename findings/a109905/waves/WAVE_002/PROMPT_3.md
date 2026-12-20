# Project A109905 — Wave 2, Agent 3: Shifted-Prime Divisor-Pair Representation ($p - 1 = uv$, $u + v = n$)

You are **Agent 3** in **Wave 2** (five parallel OpenCode Subquadratic agents) for Project A109905.

## Context (DO NOT repeat Wave 1!)
Wave 1 established:
- Singular series $\mathfrak{S}(n) = \prod_p \left(1 - \frac{(n^2+4 \mid p)}{p-1}\right) \gg 1/\log n$ unconditionally ($\gg 1/\log\log n$ GRH). (Note Audit catch: the $p^2 \mid n^2+4$ correction to $\log\mathfrak{S}(n)$ vs $-\log L(1,\chi)$ can be $O(\log\log\log n)$, not $O(1)$, which still leaves $\lambda(n) \gg n / (\log^2 n \log\log n) \to \infty$.)
- Fixed-$n$ Selberg sieve yields $\gg n/\log n$ values that are $P_1$ or $P_2$ (parity barrier).
- Swapping $(n, k)$ with fixed $k$ gives Dirichlet per-$k$ infinitude, and bare second moment gives only $28/27 > 1$.

## Strict Rules
- **NO brute-force search**, NO scanning for $a(n) = 0$, NO Monte Carlo.
- Never assume Bateman–Horn, Schinzel H, Landau, or GRH as proved.
- Verify any arXiv paper via `arxiv` MCP cleanly (do NOT run huge search loops — at most 3–5 targeted queries!). Mark unverified citations honestly.
- Do NOT edit `ProofGen/`. Write ONLY to `findings/a109905/waves/WAVE_002/AGENT3.md`.

## Wave 2 Assignment: The Shifted-Prime Factorization Reformulation!
Observe the exact equivalence:
$$a(n) > 0 \iff \exists \text{ prime } p,\; \exists u, v \ge 1:\; u + v = n \;\land\; uv = p - 1.$$
Equivalently, $n$ is the **sum of a complementary divisor pair** $d + (p-1)/d$ of a shifted prime $p - 1$!
$$\mathcal{A} := \{ n \ge 1 : a(n) > 0 \} = \{ d + (p - 1)/d : p \text{ prime},\; d \mid p - 1 \}.$$
**THIS IS A COMPLETELY DIFFERENT VIEW FROM FIXED-$n$ QUADRATICS!**

Investigate rigorously:
1. **The inverse problem (covering $\mathbb{N}$ by $\{d + (p-1)/d\}$):**
   - Look at the set of $n$ hit by primes $p \le X^2/4$:
     - $d = 1$ gives $n = p$ (density $1/\log X$).
     - $d = 2$ gives $n = (p+3)/2$ (density $\approx 2/\log X$).
     - $d = 3$ gives $n = (p+8)/3$ (for $p \equiv 1 \pmod 3$, density $\approx 3/(2\log X)$).
     - General $d \le D$: $n = (p + d^2 - 1)/d$ hits integers $\equiv d^{-1}(d^2-1) \pmod{\cdot}$ — wait: $u \cdot d + 1 = p$ gives $n = u + d$, i.e. **for every $p \le X$, each divisor $d \mid p - 1$ hits $n = d + (p-1)/d$!**
   - **STOP AND CHECK THE *ALMOST-ALL* QUESTION VIA $p - 1 = d u$:**
     Consider $n \le X$ and primes $p \in [X, c X^2]$.
     By **Ford (2008)** (*The distribution of integers with a divisor in a given interval*, Ann. of Math. 168, 367–433), **almost all** integers — and **most shifted primes $p - 1$** — have divisors in dyadic intervals $[y, 2y]$ with known probability $\asymp (\log y)^{-\delta} (\log\log y)^{-3/2}$ where $\delta = 1 - \frac{1+\log\log 2}{\log 2} \approx 0.08607$!
     - **WAIT:** Does a **normal** shifted prime $p - 1 \le X^2/4$ have a divisor $d \asymp X$ (so that $u = (p-1)/d \asymp X$ and hence $n = d + u \asymp X$)?
     - **Compute the exact total count** of pairs $(p, d)$ with $p \le X^2/4$ prime, $d \mid p - 1$, $d + (p-1)/d \le X$ (we already got $\asymp X^2/\log X$!), **AND check what happens to the *multiplicity* $\tau(p-1; d \in [y, 2y])$ and *second moment* or *Ford–Konyagin–Luca / Maynard / Matomäki–Shao / Baker–Harman / Fouvry / Bombieri–Friedlander–Iwaniec* theorems on shifted primes with restricted divisor sums!**
2. **Check the *exact* `H`-function / Erdős–Hooley–Ford density connection for the exceptional set $E(X) = \{n \le X : a(n) = 0\}$!**
   - Specifically: compare A109905 with the famous **Erdős multiplication table / divisor-sum** problems and **Goldbach-like exceptional set** theorems (Montgomery–Vaughan 1975, Pintz 2018)!
   - Can **weighted Cauchy–Schwarz** (fixing the weight $w(n) = \frac{1}{n \mathfrak{S}(n)}$ — wait, Wave 1 showed unweighted gave $28/27 > 1$ purely because $\lambda(n) \propto n$ on $[N, 2N]$! On a **short dyadic** window $[X, X(1+\varepsilon)]$ or dividing $r(n)$ by $n$, the $28/27$ factor vanishes → **$1 + o(1)$**!) — **WHOA!! CHECK `WAVE_001/AGENT3.md` §3.3!**
     The $28/27$ in Wave 1 came from integrating $x^2$ vs $x$ over $[1, 2]$ ($\frac{\int_1^2 x^2}{\left(\int_1^2 x\right)^2} = \frac{7/3}{9/4} = \frac{28}{27}$)! **On $[X, (1+\varepsilon)X]$ or with weight $w_n = 1/n$, that ratio is $1 + O(\varepsilon^2) \to 1$!**
     The **real** remaining term is the variance of $\mathfrak{S}(n)$ (is $\sum_{n \le X} \mathfrak{S}(n)^2 \sim \left(\sum_{n \le X} \mathfrak{S}(n)\right)^2 / X$? Compute $\frac{\mathbb{E}[\mathfrak{S}(n)^2]}{\mathbb{E}[\mathfrak{S}(n)]^2}$ explicitly — **it's a constant $> 1$ or $= 1$?!** Compute the local factor at every prime $p$!) AND the pair-correlation term $\sum_{k_1 \neq k_2}$!
3. **Check *unconditional* results on `p - 1` having a divisor pair with prescribed sum `n`:**
   - Also check the **fixed-ratio** subfamily `a(n) > 0` for `n = u + v` using **Iwaniec / Chen's theorem / Fouvry / Bombieri–Vinogradov** for $p = uv + 1$!
   - **WAIT — CHECK `Chen's theorem`:** Does Chen's theorem say anything? No, Chen represents $2N = p + P_2$, not $p - 1 = u(n-u)$. What about **Primes of the form $p = 1 + u v$ with $u \le v$ and $u + v = n$** vs **Shifted primes with a prime factor in $[X, X^2/4]$**?
   - **Check `n = 2m` and `p ≡ 1 (mod d)`** via **Bombieri–Vinogradov**! If $n$ is fixed, $k$ ranges over $[1, n/2]$; if we pick **one** prime $p \le n^2/4 + 1$ and ask whether $p - 1$ factors as $u(n-u)$, that asks whether $n^2 - 4(p-1)$ is a square!
   - **Check the **square-sieve / Heath-Brown / Friedlander–Iwaniec** count** for `#{(p, r) : p ≤ X^2/4, p = M - r^2}` averaged over $M \in [X^2/4, X^2/4 + X]$ (**literally** an interval of $X$ values of $M$ = `m^2 + 1` or `n^2 + 4`!!)!
   - **OH, WAIT:** Averaging over $n \le X$ gives `#{(n, k) : n ≤ X, 1 ≤ k ≤ n/2, P_n(k) prime} ~ c X^2 / log X` (using BV!). Now check if **any** theorem in literature (e.g., **Erdős, Maier–Pomerance, Ford, Baier–Zhao, Perelli–Pintz, Mikawa, Matomäki**) proves **almost all $n \le X$** have a prime of the form $k(n-k)+1$ — OR prove **exactly** what theorem is missing (e.g., $\mathbb{E}[\mathfrak{S}^2] / \mathbb{E}[\mathfrak{S}]^2$ + uniform pair correlations)!
4. **Deliver exact proofs, literature citations (honestly labelled), and Lean-ready statements** (including `a_pos_iff_exists_shifted_prime_factorization`).

Write `findings/a109905/waves/WAVE_002/AGENT3.md` and conclude with a 3-line summary.
