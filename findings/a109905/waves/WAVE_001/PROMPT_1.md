# Project A109905 — Wave 1, Agent 1: Algebraic Structure and Theorem Reduction

You are **Agent 1** in a five-agent parallel mathematical research wave investigating OEIS A109905.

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
- Use rigorous mathematical reasoning, exact algebraic identities, and complete proofs.
- Read `findings/a109905/INITIAL_RESEARCH.md`, `findings/a109905/PROOF_DEPENDENCIES.md`, and `ProofGen/A109905/Divisibility.lean` first.
- Use MathMind MCP (`analyze_structure`, `search_representations`, `generate_intermediate_lemmas`, `knowledge_query`, `knowledge_store`) if helpful; do NOT use `attack_conjecture`, `experiment`, or `orchestrate_reasoning`.
- Do NOT edit any file under `ProofGen/`. Write your complete report ONLY to:
  `findings/a109905/waves/WAVE_001/AGENT1.md`
- You may use `uv run --with sympy python -c "..."` strictly to double-check exact symbolic identities (not to scan integers for zeros).

## Specific Wave 1 Research Assignment
1. **Deep analysis of the centered form** $4P_n(k) = (n^2 + 4) - d^2$ where $d = n - 2k$ ($d \equiv n \pmod 2$, $0 \le d \le n - 2$).
   - Derive exact consequences of $n^2 + 4$ never being a square for $n > 0$, and analyze whether $n^2 + 4$ being near a square (e.g., $n = 2t$ vs $n = 2t+1$, or $n = 6m$ giving $P_{6m}(6j) = 9m^2 + 1 - 9(m-2j)^2$) gives nontrivial factorization or divisor structure.
2. **Exact prime-factor forcing reductions beyond $6 \mid n$:**
   - What happens when $p \mid n$ for an arbitrary prime $p$? We already proved $k^2 \equiv 1 \pmod p \implies p \mid P_n(k)$.
   - For $p = 5$, $k \equiv \pm 1 \pmod 5$ forces $5 \mid P_n(k)$; what about $k \equiv 0, 2, 3 \pmod 5$?
   - For general prime $p \mid n$, characterize the exact fraction of residue classes $k \bmod p$ that are killed automatically vs survive, and determine the exact surviving residue set for $n = M m$ where $M = \prod_{i} p_i^{e_i}$.
   - **Key question:** For $n = 6m$, we proved $6 \mid k$ so $P_{6m}(6j) = 36j(m-j) + 1 \equiv 1 \pmod{36}$. Prove the exact congruence mod $72$ (and mod higher powers of $2$ and $3$) for all $m \bmod 4$ and $j \bmod 4$, and determine whether every nontrivial zero $n$ is forced into specific congruence classes mod $12, 24, 36, \dots$ or not.
3. **Shift, difference, and pairing identities:**
   - Derive exact identities connecting $P_n(k)$, $P_n(k+h)$, $P_n(k-h)$, and $\gcd(P_n(k), P_n(k'))$.
   - Specifically compute $\gcd(P_n(k), P_n(k+h))$ in terms of $n, k, h$ and identify any divisor-forcing implications (e.g., when $P_n(k_1) \mid P_n(k_2)$).
4. **Polynomial irreducibility & reducibility over $\mathbb{Z}$ and $\mathbb{Q}(\sqrt{D})$:**
   - Analyze when $f_m(j) = 36j(m-j)+1$ or $P_{Mm}(Mj+r)$ splits over $\mathbb{Z}[j]$, or factors via a parametric substitution $m = g(t)$.
   - Note: if $P_n(k)$ factors identically as a product of two linear polynomials in $k$ over $\mathbb{Z}$ for some $n$, that happens iff $n^2 + 4$ is a square (impossible for $n > 0$)! What about **piecewise** or **residue-class** factorizations $P_n(aj + b)$ when $a$ is fixed and $n$ is parameterized? Prove the exact necessary and sufficient condition (discriminant condition!).
5. **Deliver a ranked table of proved lemmas** (with complete line-by-line proofs, exact hypotheses, exceptional cases, Discovery Class 1–5, Difficulty 1–5) plus concrete Lean 4 theorem signatures ready for formalization.

Keep every claim strictly proved or explicitly flagged as `CANDIDATE` / `OPEN`. Finish by writing `findings/a109905/waves/WAVE_001/AGENT1.md` and printing a brief completion summary.
