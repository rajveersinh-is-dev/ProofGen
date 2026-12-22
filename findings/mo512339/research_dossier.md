# Mathematical Research Dossier: MathOverflow Question 512339

## 0. Environment & Repository Baseline

- **Workspace**: `/home/antigravity` started empty with no pre-existing ProofGen repository, no pre-existing user changes, and no preinstalled Lean/elan/lake toolchain.
- **Initialized Repository**: `/home/antigravity/proofgen` (Git initialized).
- **Lean Toolchain**: `leanprover/lean4:v4.37.1` (installed via `elan 4.5.0`).
- **Mathlib Version**: `mathlib4` tag `v4.37.1` (9,211 precompiled `.olean` files fetched via `lake exe cache get`).
- **Baseline Build**: `lake build` succeeded (exit code 0, 18,449 jobs, 6.0s for `ProofGen`).

---

## 1. Candidate Problem Discovery & Comparison

Seven candidate open problems were discovered and evaluated across MathOverflow, arXiv, Erdős Problems (`erdosproblemaday.com`), and OEIS:

| # | Candidate | Source | Open Status | Significance | Feasibility | Formalizability |
|---|---|---|---|---|---|---|
| 1 | **MO 512339 — Convolution Moment Inequality (non-cyclic)** | Veronica Phan, MathOverflow 512339 (2026-06-16); comments by Peter Mueller (2026-06-17) | **Confirmed open** (0 answers to Q1; Q1 $n=2,3$ and proof of sharp $C_1$ remain unanswered; implies unfair 0–1 polynomial conjecture) | Very High | High for $n=1$ sharp, $(1,m)$ cyclic/non-cyclic uniform bound, $n=2$ existence, and $C_n^* \le 1 + o(1)$; general $n$ very hard | Very High (pure finite real algebra) |
| 1b | MO 512339 — Prime-modulus cyclic variant | Jonathan Love comment on MO 512339 (2026-06-20) | **Already refuted** (Zenodo 24766581, *"The cyclic convolution defect can vanish at prime modulus"*, independently rediscovered here before literature check caught Zenodo!) | Low-Medium | Refuted | Very High |
| 2 | MO 514705 — Further algebraic strengthening of Frankl's conjecture | Veronica Phan, MathOverflow 514705 (2026-08-27) | **Confirmed open** (0 answers; implies Frankl's union-closed sets conjecture at $m=0$) | Very High | High for $m=n-1, n-2$ (elementary) and possibly $m=n-3$; general $m$ very hard | Very High |
| 3 | MO 511338 — Frankl-like conjecture for $k$-union-closed families | Veronica Phan, MathOverflow 511338 (2026-05-16); Choice1979 answer (2026-05-27) | **Confirmed open** for $k < 1 + \lceil\log_2 n\rceil$ and optimal threshold | Medium-High | Medium-High | Very High |
| 4 | MO 508520 — Minimum max entry of $O \in SO(n)$, $n \equiv 2 \pmod 4$ | Ian Gershon Teixeira, MathOverflow 508520 (2026-02-25 / 2026-03-05) | **Confirmed open** for $n=5, 6, 10, 14, \dots$ ($n=3$ proved in thread by D. Meyer) | High | Low-Medium for $n=6$ global proof | Medium-High |
| 5 | MO 518334 — Minimum silhouette area after two folds of equilateral triangle | Md. Rad Sarar Anando, MathOverflow 518334 (2026-12-01) | **Confirmed open** (0 answers; conjectured $2 - \sqrt{3}$) | Medium | Medium | Medium |
| 6 | Pillai's function primality (MO 496298 / OEIS A018804) | Jon23, MathOverflow 496298 (2025-06-17) | **Refuted** (counterexample $n = 23492890653051$, June 2025) | — | Excluded | — |
| 7 | Erdős Problem #1139 — Gaps in almost primes | `erdosproblemaday.com/problem/1139` (updated 2026-11-29) | **Confirmed open** | Very High | Very Low (analytic sieve theory) | Medium |

### Why Candidate 1 (MO 512339) Was Selected

1. **Mathematical significance**: Directly linked to the celebrated **unfair 0–1 polynomial conjecture** (Letac c. 1969; Filaseta 1999; Ghidelli 2022; Hare 2025; Dvorsky 2026; Kenjaev 2026; Baravelli 2026).
2. **Active, verified open subproblems**:
   - **Q1 (general $n$)**: Remains open (0 answers on MO 512339).
   - **Q1 ($n = 2$ and $n = 3$)**: Explicitly asked by Peter Mueller on 2026-06-17; unanswered.
   - **Q1 ($n = 1$ sharp constant)**: Peter Mueller conjectured $C_1^*$ is the real root of $4x^3 - 59x^2 + 362x - 1251 = 0$ ($\approx 8.41112$), without a proof.
   - **Q2 (modulo-$N$ cyclic variant, $n = 1$)**: ArchiMa (MO answer 512453, 2026-06-19) refuted Q2 only for $n \ge 2$ and even $N$; Zenodo 24766581 refuted Q2 for $n \ge 2$ and all odd primes $p \ge 5$ (admissible $p > 2n+1$). **The $n = 1$ case of Q2 for all $N \ge 2$ was explicitly noted by Veronica Phan as "tricky" and appears completely open!**
   - **Q1 ($(1, m)$ case, arbitrary $m \ge 1$)**: Uniform bound independent of $m$ follows immediately from Q2 ($n=1$) by appending a single zero!
3. **Lean 4 formalizability**: Every object is a finite sum over `Fin n` or `Fin N` in `ℝ` — ideal for kernel-verified proofs with zero `sorry`, zero `native_decide`, and only standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## 2. Exact Problem Statement (MO 512339)

For any finite tuple of nonnegative real numbers $v = (v_0, \dots, v_{m-1}) \in \mathbb{R}_{\ge 0}^m$, define the **uniformity defect** (moment functional):
$$F(v) := \left(\sum_{k=0}^{m-1} v_k\right)\left(\sum_{k=0}^{m-1} v_k^3\right) - \left(\sum_{k=0}^{m-1} v_k^2\right)^2 = \sum_{0 \le k < l < m} v_k v_l (v_k - v_l)^2 \ge 0.$$

**Key property**: $F(v) = 0 \iff$ all nonzero entries of $v$ are equal $\iff$ the polynomial $P_v(t) = \sum_{k=0}^{m-1} v_k t^k$ is a scalar multiple of a $0$–$1$ polynomial.

- **Question 1 (Non-cyclic convolution, OPEN)**: For each integer $n \ge 1$, does there exist $C_n > 0$ such that for all $x = (x_0, \dots, x_n), y = (y_0, \dots, y_n) \in \mathbb{R}_{\ge 0}^{n+1}$, setting $z_k = \sum_{i+j=k} x_i y_j$ ($0 \le k \le 2n$),
  $$C_n F(x) F(y) \le F(z)?$$
- **Question 2 (Cyclic convolution mod $N$)**: For $n \ge 1$, $N > 2n + 1$, $x \in \mathbb{R}_{\ge 0}^{n+1}$, $y \in \mathbb{R}_{\ge 0}^N$, setting $z_k = \sum_{i=0}^n x_i y_{(k-i) \bmod N}$, does there exist $C_n > 0$ such that
  $$C_n F(x) F(y) \le F(z)?$$
  - Known false for $n \ge 2$ and even $N > 2n+1$ (ArchiMa, MO 512453, 2026-06-19).
  - Known false for $n \ge 2$ and prime $p > 2n+1$ (Zenodo 24766581, 2026).
  - **Open for $n = 1$ and arbitrary $N \ge 2$** (and our conjecture: holds with the **exact sharp constant $C_1^{\mathrm{cyc}} = 4$** for all $N \ge 2$!).

---

## 3. Categorized Knowledge Inventory

### 3.1 Established Mathematical Facts (with verifiable sources)
1. $F(v) = \sum_{k < l} v_k v_l (v_k - v_l)^2 \ge 0$, vanishing iff all positive entries of $v$ are equal (elementary Lagrange-type identity; MO 512339).
2. Existence of $C_n > 0$ for all $n$ in Question 1 implies the unfair $0$–$1$ polynomial conjecture (Veronica Phan, MO 512339).
3. Unfair $0$–$1$ polynomial conjecture holds for palindromic products (Krasner & Ranulac 1937), for factors of degree $\le 4$ and $1 + ax^2 + x^5$ (Ghidelli 2022, arXiv:2209.09843), computationally for factors of degree $\le 15$ with 975 unresolved sign patterns (Hare 2025, arXiv:2307.07363), and for trinomial factors (Dvorsky 2026, arXiv:2608.19173; Kenjaev 2026; Baravelli 2026, Hexagon 2611.00674v3).
4. Hare's $\epsilon$-unfair conjecture was proved in Sept 2026 (arXiv:2609.09215v1): coefficients of factors can lie in $[-\alpha, 1+\alpha]$ with $\alpha = O(m^{-2})$. (Does not violate nonnegativity.)
5. Question 2 fails for every $n \ge 2$ and even $N > 2n+1$ (ArchiMa, MO 512453) and for every $n \ge 2$ and prime $p > 2n+1$ (Zenodo 24766581, using $x = (a, 1, a)$ with $a = \frac{1}{2\cos(\pi/p)}$ and $y_k = 1 + \varepsilon \cos(2\pi \frac{p-1}{2} k / p)$).

### 3.2 Conjectures by Existing Researchers
1. **Unfair $0$–$1$ polynomial conjecture** (Letac c. 1969; MO 339137): Every monic factorization $C = AB$ with $A, B \in \mathbb{R}_{\ge 0}[x]$ and $C$ a $0$–$1$ polynomial has $A, B$ both $0$–$1$ polynomials.
2. **MO 512339 Question 1** (Veronica Phan, 2026-06-16): Existence of $C_n > 0$ for all $n \ge 1$.
3. **MO 512339 $n = 1$ sharp constant** (Peter Mueller, 2026-06-17): $C_1^*$ is the real root of $4x^3 - 59x^2 + 362x - 1251 = 0$ ($\approx 8.41112$).

### 3.3 Computational Observations (Hypotheses Only, Not Proofs)
1. For $n = 1$, $R(a, b) = \frac{F((1,a)*(1,b))}{F(1,a)F(1,b)}$ appears minimized at $a = b = u^*$ with $u^* + (u^*)^{-1} - 2 = t^*$, $(t^*)^3 + t^* - 4 = 0$, giving $C_1^* \approx 8.411120015316618$, a root of $4C^3 - 59C^2 + 362C - 1251 = 0$.
2. For $n = 2, 3, 4$, numerical minima of $R(x, y)$ are approximately $4.93364$, $3.76371$, $3.17263$ (achieved near symmetric vectors).
3. For $x = y = (1, a, \dots, a)$ of length $n+1$ with $a = n^{-3/4}$, $F(x*x)/F(x)^2 \to 1$ as $n \to \infty$ (hence $C_n^* \le 1 + o(1)$).
4. For Question 2 at $n = 1$ (cyclic convolution $z_k = y_k + a y_{k-1 \bmod m}$):
   - Strengthened bound $F(z) \ge (1 - a^2)^2 F(y)$ **fails** for $m \ge 6$, $a = 0.1$ (ratio $\approx 0.97409$).
   - **Bound $F(z) \ge 4 F(1, a) F(y) = 4 a (1 - a)^2 F(y)$** held across all adversarial optimizations for $m \in \{2, 3, \dots, 24\}$ and $a \in (0, 1)$, approaching $1$ from above as $a \to 1^-$ on alternating vectors $y = (1, d, 1, d, \dots)$ (even $m$).
5. Independent rediscovery of Zenodo 24766581's counterexample $x = (a, 1, a)$ with $a = 1/(2\cos(\pi/p))$ to Jonathan Love's prime-modulus comment (NOT claimed as novel; cited to Zenodo 24766581).

### 3.4 Research Targets & Outcome Status
1. **Target A (Theorem 1 — Sharp $n = 1$ Non-Cyclic Bound, `ProofGen/CaseN1.lean`)**: **Complete & verified.** Exact proof of $C_1^* F(x_0, x_1) F(y_0, y_1) \le F((x_0,x_1)*(y_0,y_1))$ where $4(C_1^*)^3 - 59(C_1^*)^2 + 362 C_1^* - 1251 = 0$ ($8.4111 < C_1^* < 8.4112$), exact sharpness at $x = y = (1, u^*)$, and corollary $C_1 = 8$.
2. **Target B (Theorem 2 — Sharp Cyclic & Non-Cyclic $(1, m)$ Bound, `ProofGen/CaseBinomial.lean`)**: **Complete & verified (0 errors, 0 warnings).** Exact proof of $F_{\mathrm{cyc}}((1, a) * y) \ge 4 F(1, a) F(y)$ for all $a \ge 0$, $m \ge 1$, and $y \in \mathbb{R}_{\ge 0}^m$, exact sharpness on alternating even vectors as $a \to 1^-$, and uniform non-cyclic $(1, m)$ corollary for all $m \ge 0$.
3. **Target C (Theorem 4 — Non-Cyclic $n = 2$ Existence of $C_2 > 0$, `ProofGen/CaseN2.lean`)**: **Complete & verified.** Formalized via degree-2 unfair $0$–$1$ lemma, 12 canonical local-ball bounds ($\delta = 1/16$, $c = 1/8$), and compactness on $(K_3 \times K_3) \setminus U$ (non-constructive positive constant via `IsCompact.exists_isMinOn`).
4. **Target D (Theorem 3 — Asymptotic Upper Bound $\limsup_{n\to\infty} C_n^* \le 1$, `ProofGen/AsymptoticUpperBound.lean`)**: **Complete & verified.** Explicit proof using $x = (1, k^{-3}, \dots, k^{-3}) \in \mathbb{R}_{\ge 0}^{k^4 + 1}$ and zero-padding for all $n \ge N$.
5. **General-$n$ Q1**: **Remains open** (implies the open unfair $0$–$1$ polynomial conjecture, formalized in `ProofGen/UnfairReduction.lean`).

*Additional literature noted on Dec 22, 2026*: E. Hasanbegović, *Structural Results on the Unfair 0-1 Polynomial Conjecture*, arXiv:2611.14596 (2026-11-10).

