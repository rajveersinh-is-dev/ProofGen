# ProofGen: Formalized Partial Results for MathOverflow Question 512339

This repository contains Lean 4 (`v4.37.1`) + Mathlib formalizations and a mathematical manuscript addressing **MathOverflow Question 512339** (*"An inequality related to the unfair 0–1 polynomial conjecture"*, asked by Veronica Phan on 2026-06-16).

## Main Results

For any nonnegative vector $v = (v_0, \dots, v_{m-1}) \in \mathbb{R}_{\ge 0}^m$, define the **uniformity defect**:

```math
F(v) := \left(\sum_{k=0}^{m-1} v_k\right)\left(\sum_{k=0}^{m-1} v_k^3\right) - \left(\sum_{k=0}^{m-1} v_k^2\right)^2 = \sum_{0 \le k < l < m} v_k v_l (v_k - v_l)^2 \ge 0.
```

### Theorem 1 — Exact sharp constant for non-cyclic `n = 1` ([`ProofGen/MO512339/CaseN1.lean`](../../ProofGen/MO512339/CaseN1.lean))

Proves Peter Mueller's conjecture: for all $x, y \in \mathbb{R}_{\ge 0}^2$,

```math
C_1^* F(x) F(y) \le F(x * y),
```

where $C_1^*$ is the unique real root of $4C^3 - 59C^2 + 362C - 1251 = 0$ ($8.4111 < C_1^* < 8.4112$). Exact sharpness is achieved at a symmetric pair $x = y = (1, u^*)$, and $C_1 = 8$ follows as a corollary.

### Theorem 2 — Exact sharp cyclic binomial inequality for all `m ≥ 1` ([`ProofGen/MO512339/CaseBinomial.lean`](../../ProofGen/MO512339/CaseBinomial.lean))

Resolves **Question 2 of MO 512339** for $n = 1$ and all moduli $m \ge 1$ (in particular all $N \ge 2$) with the exact sharp constant $4$:

```math
4 F(x) F(y) \le F_{\mathrm{cyc}}(x * y) \qquad \forall\, x \in \mathbb{R}_{\ge 0}^2,\; y \in \mathbb{R}_{\ge 0}^m.
```

Sharpness holds as $a \to 1^-$ on alternating vectors $y = (1, a, 1, a, \dots)$ for all even $m = 2k \ge 2$. By padding one trailing zero, this also yields the uniform non-cyclic $(1, m)$ bound $4 F(x) F(y) \le F(x * y)$ for all $m \ge 0$ and $y \in \mathbb{R}_{\ge 0}^{m+1}$.

### Theorem 3 — Asymptotic upper bound ([`ProofGen/MO512339/AsymptoticUpperBound.lean`](../../ProofGen/MO512339/AsymptoticUpperBound.lean))

Proves $\limsup_{n \to \infty} C_n^* \le 1$: for every $C > 1$, there exists $N$ such that for all $n \ge N$, some $x \in \mathbb{R}_{\ge 0}^{n+1}$ with $F(x) > 0$ satisfies $F(x * x) < C F(x)^2$.

### Theorem 4 — Existence of `C₂ > 0` for non-cyclic `n = 2` ([`ProofGen/MO512339/CaseN2.lean`](../../ProofGen/MO512339/CaseN2.lean))

Answers Peter Mueller's question on MO 512339 for $n = 2$: there exists $C > 0$ such that $C F(x) F(y) \le F(x * y)$ for all $x, y \in \mathbb{R}_{\ge 0}^3$. (The constant is non-constructive via compactness.)

### Reduction ([`ProofGen/MO512339/UnfairReduction.lean`](../../ProofGen/MO512339/UnfairReduction.lean))

Formalizes the exact reduction showing that existence of $C_n > 0$ for all $n$ implies the open unfair 0–1 polynomial conjecture.

**Overall Status:** **Partially solved** (Question 1 for general $n \ge 3$ remains open, as it implies the open unfair 0–1 polynomial conjecture).

## Layout

- `ProofGen/MO512339/Defs.lean` — Core definitions (`defect`, `conv`, `binomCyclicConv`) and fundamental identities.
- `ProofGen/MO512339/UnfairReduction.lean` — Reduction to the unfair 0–1 polynomial conjecture.
- `ProofGen/MO512339/AsymptoticUpperBound.lean` — Theorem 3 (asymptotic upper bound $\limsup_{n \to \infty} C_n^* \le 1$).
- `ProofGen/MO512339/CaseN1.lean` — Theorem 1 (exact sharp $C_1^*$ for non-cyclic $n = 1$).
- `ProofGen/MO512339/CaseBinomial.lean` — Theorem 2 (exact sharp cyclic binomial bound and non-cyclic $(1, m)$ corollary).
- `ProofGen/MO512339/CaseN2.lean` — Theorem 4 (existence of $C_2 > 0$ for non-cyclic $n = 2$).
- `ProofGen/MO512339/Main.lean` — Module barrel.
- `findings/mo512339/audit.lean` — `#print axioms` audit script for all 35 principal theorems.
- `findings/mo512339/manuscript.md` — Research manuscript (Abstract + Sections 1–12).
- `findings/mo512339/research_dossier.md` — Candidate discovery, literature background, and open-status verification.
- `findings/mo512339/research_log.md` — Chronological research log (including failed hypotheses and fixes).
- `findings/mo512339/verification_report.md` — Build commands, exit codes, axiom audit, placeholder audit, and limitations.

## Reproducing the Build & Audits

```bash
# Build MO 512339 module barrel (or run `lake build` for the full ProofGen repo)
lake build ProofGen.MO512339.Main

# Run axiom audit on all 35 principal theorems
lake env lean findings/mo512339/audit.lean

# Check for prohibited placeholders, custom axioms, or unsafe constructs
rg -n "(sorry|admit|oops|axiom |unsafe |believe_me|native_decide|implemented_by|@\[extern|set_option.*check)" ProofGen/MO512339/
```

## Notes on Prior Work

- The prime-modulus cyclic variant posed by Jonathan Love (comment on MO 512453, 2026-06-20) is **already refuted** by Zenodo record 24766581 (*"The cyclic convolution defect can vanish at prime modulus"*, 2026). We cite that result and do not claim priority for it.
- Even-modulus cyclic counterexamples for $n \ge 2$ are due to ArchiMa (MO answer 512453, 2026-06-19).
