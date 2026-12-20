# Project A109905 — Wave 1, Agent 3: Analytic Number Theory and Prime-Forcing Theorems

You are **Agent 3** in a five-agent parallel mathematical research wave investigating OEIS A109905.

## Exact Problem
Define $P_n(k) = k(n-k) + 1$ for $n, k \in \mathbb{N}$ and
$$a(n) = \sup\{ P_n(k) : 1 \le k \le \lfloor n/2 \rfloor,\; \operatorname{Prime}(P_n(k)) \}$$
with $\sup \emptyset = 0$. Known positive zeros: $\{1, 6, 30, 54\}$.
OEIS A109905 notes no other zero for $n \le 10^9$ (background provenance only, not proof).

Terminal targets (mutually exclusive):
- **Outcome A (`conjecture`):** $\exists n > 0,\; a(n) = 0 \land n \notin \{1,6,30,54\}$.
- **Outcome B (`noAdditionalZeros`):** $\forall n > 0,\; a(n) = 0 \implies n \in \{1,6,30,54\}$.

## Mandatory Rules
- **NO brute-force search**, NO random candidate generation, NO Monte Carlo, NO pattern guessing.
- Never assume Bateman–Horn, Schinzel's hypothesis, Landau's $m^2+1$ conjecture, Legendre's conjecture, or GRH as proved! Conditional results may be noted ONLY to clarify the barrier, never as a resolution.
- Read `findings/a109905/INITIAL_RESEARCH.md` and `findings/a109905/PROOF_DEPENDENCIES.md` first.
- Use the `arxiv` MCP server (and MathMind MCP read/knowledge tools if helpful) to locate **real, verified literature**; do NOT use `attack_conjecture`, `experiment`, or `orchestrate_reasoning`.
- Do NOT edit any file under `ProofGen/`. Write your complete report ONLY to:
  `findings/a109905/waves/WAVE_001/AGENT3.md`

## Specific Wave 1 Research Assignment
1. **Exact analytic translation of $a(n) > 0$:**
   We need, for every large $n$, at least one **prime** in the set
   $$\mathcal{S}_n = \{ k(n-k) + 1 : 1 \le k \le \lfloor n/2 \rfloor \}
   = \left\{ \frac{n^2 + 4 - d^2}{4} : d \equiv n \pmod 2,\; 0 \le d \le n - 2 \right\}.$$
   Notice the crucial scaling:
   - The number of values is $\approx n/2$.
   - The values have size $x \in [n,\; n^2/4 + 1]$, so the polynomial degree is $2$ and the interval length is $\approx x^{1/2}$!
   - By the Prime Number Theorem heuristic / singular series, the expected number of primes in $\mathcal{S}_n$ is
     $$\asymp \mathfrak{S}(n) \cdot \frac{n}{\log n}, \qquad
     \mathfrak{S}(n) = \prod_p \frac{1 - \omega_n(p)/p}{1 - 1/p},$$
     where $\omega_n(p) = \#\{k \bmod p : k(n-k)+1 \equiv 0 \pmod p\}$.
   - **Compute $\mathfrak{S}(n)$ explicitly** (including the $p = 2$ factor and the Legendre symbol $\left(\frac{n^2+4}{p}\right)$ for odd $p$!) and check whether $\mathfrak{S}(n)$ is bounded below unconditionally or can be driven small (e.g. for $n = \prod_{p \le y} p$)!
   - **Check the singular-series minimum over $n \le X$!** This directly informs Programme B (could a very smooth $n$ with $\left(\frac{n^2+4}{p}\right) = +1$ for all small $p \nmid n$ suppress $\mathfrak{S}(n)$ toward $0$ fast enough to make $\mathfrak{S}(n) \cdot n / \log n \ll 1$, OR is $\mathfrak{S}(n) \gg (\log\log n)^{-C}$ so that probabilistically zeros cannot persist for large $n$?!).
2. **Survey unconditional prime-existence theorems for quadratic polynomials & shifted squares:**
   Check exact hypotheses and consequences of:
   - **Iwaniec (1978)** — $P_2$ almost-primes of $n^2 + 1$ (and general irreducible quadratics $ax^2+bx+c$).
   - **Baier–Zhao / Harman / Matomäki / Baker–Harman–Pintz** — primes in short intervals $[x - x^\theta, x]$ ($\theta = 0.525$) vs primes of the form $M - d^2$ (note: here $d$ varies over ALL $[0, n-2]$, so $M - d^2$ spans $[n, M]$, NOT a short interval of length $x^{1/2}$ — it is a **sparse sequence of density $x^{-1/2}$**!).
   - **Friedlander–Iwaniec (1998)** ($x^2 + y^4$), **Heath-Brown (2001)** ($x^3 + 2y^3$), **Maynard (2020)** — do any apply for fixed $n$? What about for **almost all $n$** (average over $n$)?
   - **Sierpiński / Schinzel / Bunyakovsky / Green–Tao / Maynard–Tao** — any unconditional result guaranteeing a prime in a set of $n/2$ values of a fixed quadratic polynomial $k(n-k)+1$?
   - **Prime-forcing for small $k$:** $P_n(1) = n$, $P_n(2) = 2n-3$, $P_n(3) = 3n-8$, ..., $P_n(k) = kn - (k^2-1)$ — notice that as $k$ varies with $n$ fixed, this is a **non-linear** sequence, whereas $n$ varies over a family! Does **Dirichlet's theorem** or **Linnik's theorem** give anything for $a(n) > 0$ on structured families?
   - **Exact verdict on Programme A:** Is proving `noAdditionalZeros` unconditionally **beyond current analytic number theory** (and if so, isolate the exact theorem-level barrier, e.g. compare with the $q$-analogue of Landau's problem / least prime of the form $M - r^2$ / prime in a quadratic progression of length $\asymp \sqrt{M}$)? Or is there a known unconditional theorem (e.g., **zero-density**, **large sieve**, **Brun–Titchmarsh**, **Erdős-type Turán/bounding argument**) that actually touches this problem?
3. **Check whether there is a known unconditional upper bound on the exceptional set** $\{n \le X : a(n) = 0\}$!
   - Can one prove unconditionally (e.g., via sieve upper bounds or parity/Chebyshev or switching $n$ and $k$!) that almost all $n$ satisfy $a(n) > 0$?
   - **AHA — IDEA TO CHECK RIGOROUSLY:** Swap the quantifiers! Fix $k$ and let $n$ vary: $k(n-k)+1 = kn + (1 - k^2)$ is a **linear** arithmetic progression in $n$ with $\gcd(k, 1 - k^2) = 1$! By Dirichlet / Bombieri–Vinogradov / Siegel–Walfisz / Linnik / Brun–Titchmarsh, for each fixed $k$, $kn + 1 - k^2$ is prime for a positive proportion of $n$ (relative to $1/\log n$), and summing over $k$ gives an unconditional **upper bound on $\#\{n \le X : a(n) = 0\}$**! Derive the sharpest unconditional bound on $\#\{n \le X : a(n) = 0\}$ (e.g. via Selberg/large sieve or **Gallagher / Montgomery–Vaughan / Erdős–Wagstaff** or elementary double counting!).
   - Does swapping $n$ and $k$ give a **universal** result for ALL $n$, or only an almost-all result (and quantify the exact gap between $o(X)$ and $0$)?
4. **Produce a literature table** with exact citations (author, year, arXiv ID if fetched, exact theorem statement, exact hypotheses, unconditional vs conditional, consequence for A109905).

Write your complete report to `findings/a109905/waves/WAVE_001/AGENT3.md`.
