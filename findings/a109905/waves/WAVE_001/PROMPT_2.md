# Project A109905 — Wave 1, Agent 2: Congruence Theory and Modular Coverings

You are **Agent 2** in a five-agent parallel mathematical research wave investigating OEIS A109905.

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
- Do NOT search for an $N$ by scanning integers! Construct rigorous congruence/covering arguments and prove their properties algebraically.
- Read `findings/a109905/INITIAL_RESEARCH.md`, `findings/a109905/PROOF_DEPENDENCIES.md`, and `ProofGen/A109905/Divisibility.lean` first.
- Use MathMind MCP (`analyze_structure`, `search_representations`, `generate_intermediate_lemmas`, `knowledge_query`, `knowledge_store`) if helpful; do NOT use `attack_conjecture`, `experiment`, or `orchestrate_reasoning`.
- Do NOT edit any file under `ProofGen/`. Write your complete report ONLY to:
  `findings/a109905/waves/WAVE_001/AGENT2.md`
- You may use `uv run --with sympy,z3-solver python -c "..."` strictly to verify exact algebraic/CRT/covering identities (NOT to scan candidates for $a(n)=0$).

## Specific Wave 1 Research Assignment
1. **Exact local congruence structure of $P_n(k) \equiv 0 \pmod q$:**
   - For every prime power $q = p^e$ (especially $p = 2, 3, 5, 7, 11, 13$ and general $p$), completely classify the solution set $\{k \bmod p^e : P_n(k) \equiv 0 \pmod{p^e}\}$ as a function of $n \bmod p^e$.
   - Specifically separate:
     - $p \mid n$ (where $k^2 \equiv 1 \pmod p$ has exactly $2$ solutions for odd $p$ and $1$ for $p=2$, and lift via Hensel's lemma to $p^e$!),
     - $p \nmid n$ (where $(n-2k)^2 \equiv n^2 + 4 \pmod p$ has $0$, $1$, or $2$ solutions depending on $\left(\frac{n^2+4}{p}\right)$, and handle $p = 2$ separately!).
   - **Critical special case $p = 2$:** Classify $P_n(k) \bmod 2^e$ for all $e = 1, 2, 3, 4$. Show exactly when $2 \mid P_n(k)$ (and when $4 \mid P_n(k)$, etc.)!
2. **Exact covering-system formulation for Programme B:**
   - Consider constructing an infinite congruence class $n \equiv r \pmod M$ (with CRT constraints on $n \bmod q_i$ for a finite set of primes $q_1, \dots, q_t$) such that a finite set of primes $\mathcal{Q} = \{q_1, \dots, q_t\}$ covers ALL $k \in \mathbb{Z}$ via $P_n(k) \equiv 0 \pmod{q_i}$ for some $i$!
   - **MAJOR MATHEMATICAL QUESTION:** Can a **true covering system over all $\mathbb{Z}$** exist for $P_n(k)$ using distinct primes $q_1, \dots, q_t$ (or distinct prime powers $q_i^{e_i}$)?
     - Notice: for each prime $q_i$ with $\left(\frac{n^2+4}{q_i}\right) = 1$, $q_i$ covers **two** residue classes $k \equiv \frac{n \pm s_i}{2} \pmod{q_i}$ (symmetric around $n/2$!).
     - Even MORE strongly: in **both** the distinct-moduli prime case AND the prime-power case, **every** prime $q$ with $q \nmid 4$ covers at most $2$ classes mod $q$, and wait — does the **total density** $\sum_{p \in \mathcal{Q}} \frac{2}{p}$ diverge (so density is no obstacle by itself), while **Hough (2015) / BBMST (2022)** or **self-covering / symmetric-pair** obstructions apply?!
     - Carefully check the exact hypotheses of Hough (2015) and Balister–Bollobás–Morris–Sahasrabudhe–Tiba (2022)! Do they rule out a **2-class-per-prime** (symmetric pair) covering of $\mathbb{Z}$ with prime (or prime-power) moduli?
     - Even better: check **whether a covering system for $P_n(k)$ can avoid the minimum-modulus bound** because $p = 2, 3, 5, 7, \dots$ ARE all allowed here (unlike Erdős's distinct-moduli problem with large minimum modulus!).
     - Wait: for $n \equiv 6 \pmod{12}$ ($n = 6m$), the surviving variable $j$ satisfies $P_{6m}(6j) = 36j(m-j) + 1$, where $p = 2, 3$ hit **zero** values of $j$, so the **effective minimum modulus** for covering $j$ jumps to $p = 5$! Compute the exact surviving density and test whether a finite set of primes $\ge 5$ (each taking **2** symmetric classes $\pm r_p \bmod p$, or a prime power $p^e$) can cover all $j \in \mathbb{Z}$!
3. **Sieve / Lovász / Distortion method lower bound on uncovered residues:**
   - Using elementary inclusion-exclusion / exact CRT (or checking BBMST's distortion method), prove whether an infinite family $n \equiv r \pmod M$ with a **global** covering of all $k \in \mathbb{Z}$ exists, is impossible, or requires a specific prime-power configuration!
   - Also explicitly analyze the **finite-interval vs all-$\mathbb{Z}$ gap**: for a single $N$ to give $a(N) = 0$, we only need to cover $1 \le k \le \lfloor N/2 \rfloor$, NOT all $\mathbb{Z}$ — and we are ALSO allowed to exploit the "exceptional prime" rule ($P_N(k)$ composite even if not covered by small primes, as happens at $N = 30, 54$ where $17, 29, 31, 59, 101, 103$ appear!).
   - Formalize the exact distinction between:
     (i) **Pure covering class** ($P_n(k)$ divisible by some $q \in \mathcal{Q}$ for ALL $k \in \mathbb{Z}$),
     (ii) **Exceptional-free covering on $[1, \lfloor N/2 \rfloor]$** (possible when $q$ covers $k$ in a bounded interval),
     (iii) **Composite-cofactor zeros** (like $30, 54$).
4. **Check if a pure covering class $n \equiv r \pmod M$ CAN exist** by constructing one explicitly with CRT if possible (proving full coverage over $\mathbb{Z}$ + $q_i < P_n(k)$!), OR proving an exact obstruction theorem ruling out a whole family of covering constructions (with complete proof and Lean-ready statement!).

Note: Do NOT assume any unproved conjecture. Verify all external theorem citations precisely via `arxiv` MCP or state clearly if a theorem is quoted from memory without exact verification. Write `findings/a109905/waves/WAVE_001/AGENT2.md`.
