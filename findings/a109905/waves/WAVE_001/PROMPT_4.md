# Project A109905 — Wave 1, Agent 4: Constructive Number Theory and Global Arguments

You are **Agent 4** in a five-agent parallel mathematical research wave investigating OEIS A109905.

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
- Do NOT generate lists of candidate integers to scan! Every construction must be **algebraic / parameterized / CRT-based** with a proof of its coverage properties.
- Read `findings/a109905/INITIAL_RESEARCH.md`, `findings/a109905/PROOF_DEPENDENCIES.md`, and `ProofGen/A109905/Divisibility.lean` first.
- Use MathMind MCP (`analyze_structure`, `search_representations`, `generate_intermediate_lemmas`, `knowledge_query`, `knowledge_store`) if helpful; do NOT use `attack_conjecture`, `experiment`, or `orchestrate_reasoning`.
- Do NOT edit any file under `ProofGen/`. Write your complete report ONLY to:
  `findings/a109905/waves/WAVE_001/AGENT4.md`
- You may use `uv run --with sympy,z3-solver python -c "..."` strictly to verify exact algebraic identities or finite certificates of a *mathematically constructed* family.

## Specific Wave 1 Research Assignment
1. **Explain the known zeros $\{6, 30, 54\}$ structurally (NOT numerically):**
   - Look at the factorizations:
     - $n = 6 = 2 \cdot 3$: only $k = 1,2,3$ ($P = 6, 9, 10$), all killed by $p \in \{2, 3\}$.
     - $n = 30 = 2 \cdot 3 \cdot 5$: after $2, 3$, only $k = 6, 12$ survive, yielding $P_{30}(6) = 145 = 5 \cdot 29$ and $P_{30}(12) = 217 = 7 \cdot 31$. Notice $5 \mid 30$ kills $k \equiv \pm 1 \pmod 5$ (and $k = 6 \equiv 1 \pmod 5$!), while $k = 12$ was hit by $7$ ($7 \nmid 30$, since $30^2 + 4 = 904 \equiv 1 \pmod 7$!).
     - $n = 54 = 2 \cdot 3^3$: after $2, 3$, only $k = 6, 12, 18, 24$ survive, yielding $17^2$, $5 \cdot 101$, $11 \cdot 59$, $7 \cdot 103$.
   - Generalize! Why is the density of **surviving** $k \in [1, \lfloor n/2 \rfloor]$ so low when $n = 2 \cdot 3 \cdot 5 \cdots p_r$ (primorial) or $n = 6m$ with many small prime factors?
   - **Exact primorial surviving-count formula:** For $n = P_r\# = \prod_{i=1}^r p_i$ (or $n = M$ squarefree even divisible by $3$), prove the exact fraction of $k \bmod n$ NOT killed by any $p \mid n$:
     $$\prod_{p \mid n,\, p=2} \frac{1}{2} \cdot \prod_{p \mid n,\, p \text{ odd}} \frac{p-2}{p}.$$
     Note that $\prod_{p \le y} (1 - 2/p) \asymp (\log y)^{-2}$!
   - **WAIT — Compare surviving count vs CRT-coverable primes!**
     If we construct $N$ divisible by $\prod_{p \le y} p$, then:
     - $N \approx e^y$.
     - The number of surviving $k \in [1, \lfloor N/2 \rfloor]$ is $\approx N / (\log y)^2$.
     - Every odd prime $q > y$ NOT dividing $N$ kills $2/q$ of the survivors IF $\left(\frac{N^2+4}{q}\right) = +1$, and we can CHOOSE $N \bmod q$ so that $\left(\frac{N^2+4}{q}\right) = +1$ for ALL primes $q \in (y, z]$ (Wait: since $N$ is specified mod $q$, $N \bmod q$ can be chosen freely by CRT!).
     - **WAIT A SECOND!** Even with $\left(\frac{N^2+4}{q}\right) = +1$ for all $q \in (y, z]$, the fraction surviving $(y, z]$ is $\prod_{y < q \le z} (1 - 2/q) \approx \left(\frac{\log y}{\log z}\right)^2$, which is **NOT zero** for finite $z$ — it's only $\approx N / (\log z)^2$!
     - **HOWEVER**, what if $N \equiv 0 \pmod{q}$ for some $q$? That removes $2/q$ too — wait, $\prod_{p \le z} (1 - 2/p) \approx 1/(\log z)^2$ STILL never hits zero unless **covering congruences collide** so that the remaining set of $k \in [1, \lfloor N/2 \rfloor]$ is **strictly empty** (just like a covering system of $\mathbb{Z}$)!
     - Analyze whether choosing $N \equiv r_q \pmod q$ for $q \in (y, z]$ allows an **exact** covering of the surviving subset $S \subset [1, \lfloor N/2 \rfloor]$ — OR if the **size** of $S$ vs the **number of CRT degrees of freedom** ($z / \log z$ vs $N$) tells us something exact!
2. **Constructive algebraic / parametric families:**
   - Test **global algebraic constructions** where $P_n(k)$ admits a deterministic divisor for ALL $k$ in a structured subset:
     - **Sub-family 1:** $n = M \cdot m$ with $m$ small and $M$ constructed via CRT so that for EVERY $j \in [1, \lfloor m/2 \rfloor]$, a chosen prime $q_j$ divides $P_{Mm}(Mj)$? Wait: then $P_{Mm}(k)$ for $M \nmid k$ must be killed by primes dividing $M$, which works ONLY if $M$ is divisible by all primes up to something — Wait: for $p \mid M$, $p$ kills $k^2 \equiv 1 \pmod p$, NOT all $k \not\equiv 0 \pmod p$!
     - **Sub-family 2:** What about **Riesel / Sierpiński-style** covering systems applied to $N$? Specifically, can we force **every** $k \in \mathbb{Z}$ (not just $k^2 \equiv 1$) to satisfy $q \mid P_N(k)$ for some $q$ in a finite covering set $\mathcal{Q}$? Analyze the exact **Erdős covering system** analogy (recall Sierpiński numbers $k \cdot 2^n + 1$: there the covering is on the *exponent* $n$, giving a finite set of primes covering all $n$; here the covering is on $k$ in a *quadratic* $P_N(k)$ with fixed $N$!).
     - **Sub-family 3:** **Generalized quadratic covering / Euclidean prime-free intervals!** Recall Westzynthius / Erdős / Rankin / Ford–Green–Konyagin–Maynard–Tao prime-gap constructions build long intervals $[x+1, x+L]$ where every integer is divisible by a small prime $\le y$ using CRT on $x \bmod p$!
       **OH!!** Compare that with A109905:
       In A109905, for each prime $q$, choosing $N \bmod q$ determines **two** forbidden residue classes $k \equiv \frac{N \pm s_q}{2} \pmod q$ (where $s_q^2 \equiv N^2 + 4 \pmod q$).
       - Note: for $p \mid N$, the two classes are $k \equiv \pm 1 \pmod p$.
       - For $p \nmid N$ with $s_p^2 \equiv N^2+4 \pmod p$, the two classes are symmetric around $N/2$: $d = N - 2k \equiv \pm s_p \pmod p$!
       - **WAIT:** If you choose $s_p \equiv 2r_p \pmod p$ so that $d \equiv \pm s_p \pmod p$ covers the *residue classes* of $d$ in $[0, N-2]$, that's literally a **CRT covering of the centered variable $d$**, i.e., **a prime-free quadratic progression of length $N/2$**!
       - **Check how big $N$ would have to be** for an Erdős–Rankin-style CRT covering of $d \in [0, N-2]$ to succeed — wait: in Erdős–Rankin, the interval length $L$ grows like $y \frac{\log y \log\log\log y}{\log\log y}$ while $N \approx e^y \gg L$! Here $L = N/2 \approx e^y$, which is **exponentially** larger than $y \log y$!
       - Therefore, prove rigorously whether a **purely prime-modulus** Erdős–Rankin CRT choice on $N$ can cover $[0, N-2]$ for large $N$ (it faces the exact same exponential gap as Jacobsthal's function $g(N) = O(\log^2 N)$!).
       - Wait — **WHAT IF** $N$ is constructed so that $d$ is ONLY hit at small primes $q \le y$ where $q \mid N$ is NOT required, and what about **composite/global contradictions** assuming $a(n) = 0$?
3. **Investigate global contradiction routes (Programme B → Programme A bridge):**
   - Suppose $a(n) = 0$ for some $n > 54$. Derive ALL global necessary conditions on $n$ (e.g., upper bound on the smallest prime factor of $n$, lower bound on $\omega(n)$ or $\tau(n)$, upper bound on the smallest prime $q$ with $\left(\frac{n^2+4}{q}\right) = -1$? Wait: if $\left(\frac{n^2+4}{q}\right) = -1$, $q$ can't divide ANY $P_n(k)$, which makes it *easier* for $P_n(k)$ to be prime, not harder!).
   - Derive an explicit **product/size identity** for $\prod_{k=1}^{\lfloor n/2 \rfloor} P_n(k)$ (e.g., its valuation at every prime $p$ via Legendre-like counting!), and check whether $v_p\left(\prod_k P_n(k)\right)$ gives a non-trivial obstruction (like Chebyshev/Erdős proof of Bertrand's postulate!).
   - **Check the Bertrand/Chebyshev-style valuation bound!**
     Let $M_n = \prod_{k=1}^{\lfloor n/2 \rfloor} P_n(k)$.
     If every $P_n(k)$ is composite, then every $P_n(k)$ has a prime factor $p \le \sqrt{P_n(k)} \le \sqrt{n^2/4 + 1} \le n/2 + 1$!
     Therefore **every single prime factor** of $M_n$ is $\le n/2 + 1$!
     Compare:
     - $\log M_n = \sum_{k=1}^{n/2} \log(k(n-k)+1) \approx \frac{n}{2} \cdot (2 \log n - 2) = n \log n - n$!
     - On the other hand, for every prime $p \le n/2 + 1$, how many $k \in [1, \lfloor n/2 \rfloor]$ satisfy $p^e \mid P_n(k)$? At most $2 \lceil \frac{n}{2p^e} \rceil$ (for odd $p$ with $p \nmid n^2+4$)!
     - Estimate $\sum_{p \le n/2+1} \log p \sum_{e \ge 1} v_p$-contribution — compare against $n \log n - n$! Does the **Chebyshev upper bound** match $n \log n$ (exact match, like $\prod_{j=1}^n (j^2+1)$!) or produce a contradiction? **CALCULATE THIS EXACTLY** — remember for $f(k) = k^2+1$, $\log \prod_{k \le n} (k^2+1) \sim 2n \log n$ while $\sum_{p \le n} \log p \cdot \frac{2n}{p} \sim 2n \log n$ (wait: $\sum_{p \le n} \frac{\log p}{p} \sim \log n$, so the coefficient of $n \log n$ is **2** on the left and **2** on the right, wait — what about $\frac{1}{2}$ from $p \le n/2$, and what about the factor from $\left(\frac{n^2+4}{p}\right) = -1$ vs $+1$?
       **Check the coefficient of $n \log n$!!**
       - Left-hand side: $\log M_n \sim n \log n$.
       - Right-hand side: $\sum_{\substack{p \le n/2 \\ ((n^2+4)/p) = +1}} \frac{2 \cdot (n/2)}{p} \log p = n \sum_{\substack{p \le n/2 \\ ((n^2+4)/p) = +1}} \frac{\log p}{p} \approx \frac{1}{2} n \log n$!
       **WHOA!! WAIT A SECOND!!**
       A factor of $1/2$ discrepancy means the **remaining** $\frac{1}{2} n \log n$ MUST come from primes $p$ with $p^e \mid P_n(k)$ where $p \le n/2$ and $P_n(k)$ has a prime factor **$> \sqrt{P_n(k)}$** (since $P_n(k)$ is composite iff its **smallest** prime factor is $\le \sqrt{P_n(k)}$, NOT its **largest** prime factor!).
       Aha — so a composite $P_n(k)$ CAN have a prime factor $q \in (n/2, n^2/8)$ (paired with a small factor $p \le n/2$)!
       Verify this cleanly and check if a **sharp** lower bound on the number of $P_n(k)$ with **no** prime factor $\le y$ (via Brun/Selberg/large sieve!) combined with Chebyshev gives ANY contradiction — e.g. compare with the famous argument for $k^2+1$!
4. **Deliver exact proofs of every derived formula**, separating `PROVED` from `CANDIDATE` and `BARRIER`, with exact Lean-ready theorem statements.

Write your complete report to `findings/a109905/waves/WAVE_001/AGENT4.md`.
