# Research Log: MathOverflow Question 512339

Chronological record of candidate discovery, literature checks, proof attempts, failed hypotheses, reviewer findings, formalization issues, and resolutions.

---

## Entry 1 — Repository & Toolchain Setup
- Started in an empty workspace `/home/antigravity`.
- Created `/home/antigravity/proofgen` (Git initialized) with `leanprover/lean4:v4.37.1` (via `elan 4.5.0`) and `mathlib` pinned at `v4.37.1` (9,211 precompiled `.olean` files via `lake exe cache get`).
- Baseline `lake build` succeeded (exit code 0, 18,449 jobs).

## Entry 2 — Candidate Discovery & Screening
Seven candidates across MathOverflow, arXiv, Erdős Problems, and OEIS were evaluated:
1. **MO 512339** (Veronica Phan, 2026-06-16): Convolution moment inequality $C_n F(x) F(y) \le F(x * y)$, both non-cyclic (Q1) and cyclic mod $N$ (Q2). Selected as primary target.
2. **MO 514705** (Veronica Phan, 2026-08-27): Strengthening of Frankl's union-closed sets conjecture. Strong backup, not chosen.
3. **MO 511338** (Veronica Phan, 2026-05-16): $k$-union-closed families.
4. **MO 508520** (I. G. Teixeira, 2026-02-25): Minimum max entry of $O \in SO(n)$, $n \equiv 2 \pmod 4$.
5. **MO 518334** (M. R. S. Anando, 2026-12-01): Two-fold equilateral triangle silhouette area.
6. **MO 496298** (Pillai's function primality): Excluded — already refuted (counterexample $23492890653051$, June 2025).
7. **Erdős Problem #1139**: Excluded — requires deep analytic sieve theory, low feasibility for complete Lean formalization.

### Literature Catch on Prime-Modulus Variant
- Jonathan Love (comment on ArchiMa's MO 512453 answer, 2026-06-20) suggested asking Q2 for prime modulus $N = p$.
- Our search initially rediscovered the exact vanishing construction $x = (a, 1, a)$ with $a = \frac{1}{2\cos(\pi/p)}$ and $y_k = 1 + \varepsilon \cos\!\bigl(2\pi \frac{p-1}{2} k / p\bigr)$, before a literature check revealed **Zenodo 24766581** (*"The cyclic convolution defect can vanish at prime modulus"*, 2026) already proved this.
- **Decision**: Credit Zenodo 24766581 explicitly; do NOT claim priority for the prime-modulus refutation. Pivot to the open subproblems:
  - **Target A**: Prove Peter Mueller's conjectured exact sharp constant $C_1^*$ (real root of $4C^3 - 59C^2 + 362C - 1251 = 0$) for non-cyclic $n = 1$.
  - **Target B**: Solve MO 512339 Q2 for $n = 1$ and all $N \ge 2$ (and deduce non-cyclic $(1, m)$ for all $m \ge 1$).
  - **Target C (Theorem 4)**: Prove existence of $C_2 > 0$ for non-cyclic $n = 2$ (Peter Mueller's unanswered question).
  - **Target D (Theorem 3)**: Prove $\limsup_{n\to\infty} C_n^* \le 1$.

## Entry 3 — Foundational Formalization & Theorems 3 & 1
- Formalized `ProofGen/Defs.lean`: uniformity defect $F(v)$, Lagrange identity `two_mul_defect`, nonnegativity, scaling/reversal/zero-padding invariance, `defect_eq_zero_iff`, exact characterization `defect_eq_sum_mul_sq` and variational bound `defect_le_sum_mul_sq`.
- Formalized `ProofGen/UnfairReduction.lean`: exact proof that $\exists C_n > 0$ for all $n$ implies the unfair $0$–$1$ polynomial conjecture (`unfair_zero_one_of_defect_ineq`).
- Formalized `ProofGen/AsymptoticUpperBound.lean` (Theorem 3): explicit family $x = (1, k^{-3}, \dots, k^{-3})$ of length $k^4 + 1$ yielding $F(x*x) \le k^2 + 8k$ and $F(x)^2 \sim k^2$, proving $\forall C > 1, \exists N, \forall n \ge N, \exists x \in \mathbb{R}_{\ge 0}^{n+1}, F(x) > 0 \land F(x*x) < C F(x)^2$.
- Formalized `ProofGen/CaseN1.lean` (Theorem 1):
  - Fixed draft `muellerCubic_C1Star` quotient polynomial to `32t^6 + 4t^5 + 16t^4 - 108t^3 - 32t^2 + 80t - 64` (exact remainder $0$).
  - Proved `sym_ineq_C1Star` via the exact factorization `(t - tStar)^2 (2 tStar^2 t + 4) + 2 t (t - tStar)(tStar^3 + tStar - 4)`.
  - Reduced all $(a, b) \in \mathbb{R}_{\ge 0}^2$ via AM-GM / Schur-type symmetric reduction (`n1_sym_reduction`), mixed-regime reduction (`n1_mixed_reduction`), and reciprocal reversal.
  - Proved `C1Star_bounds` ($8.4111 < C_1^* < 8.4112$), `case_n1_ineq`, `case_n1_sharp`, and `case_n1_eight`.

## Entry 4 — Discovery & Adversarial Testing for Target B (Cyclic Binomial Case)
- **Failed hypothesis**: Initially tested the strengthened bound $F_{\mathrm{cyc}}((1, a) * y) \ge (1 - a^2)^2 F(y)$. The Adversarial Reviewer subagent refuted this for $m \ge 6$ at $a = 0.1$ (ratio $\approx 0.97409 < 1$).
- **Sharp conjecture**: $F_{\mathrm{cyc}}((1, a) * y) \ge 4 F(1, a) F(y) = 4 a(1 - a)^2 F(y)$ for all $a \in [0, 1]$, $m \ge 2$, $y \in \mathbb{R}_{\ge 0}^m$. Adversarial optimization across $m \in \{2, \dots, 24\}$ and $a \in (0, 1)$ found zero counterexamples, and revealed sharp convergence from above as $a \to 1^-$ on alternating vectors $y = (1, d, 1, d, \dots)$ (even $m$).
- **Phase transition discovered**: Around $a^* \approx 0.486$, the minimizing local profile changes behavior.
- **Breakthrough (two-variable telescoping potential)**: Found an explicit pointwise inequality holding for all $x, y \ge 0$ and all $a \in [0, 1]$:
  $$(1+a)(y+ax)(y+ax-1-a)^2 - t(a)x(x-1)^2 - s(a)y(y-1)^2 + b(a)\bigl((x-1)^2 - (y-1)^2\bigr) \ge 0,$$
  with $t(a) + s(a) = 4a(1-a)^2$:
  - **Regime 2 ($1/2 \le a \le 1$)**: $t = \frac{4a^2(1-a)^2}{1+a}$, $s = \frac{4a(1-a)^2}{1+a}$, $b = 2a(1-a^2)$. After substituting $S = x + y$ and $u = (x-y)/S$, the quadratic discriminant factors completely as $16 t^4 u^2 (1 - t^2)\bigl((1 - 3tu)(1 - tu) + t^4(1 - u^2)\bigr) \ge 0$ with $t = (1-a)/(1+a) \in [0, 1/3]$.
  - **Regime 1 ($0 \le a \le 1/2$)**: $t = (1+a)a^3$, $s = 4a(1-a)^2 - (1+a)a^3$, $b = 3a^2$. The $x^3$ term cancels identically, leaving a quadratic in $x$; the S-lemma multiplier $\lambda = (1-2a)(1-a)(1+9a)$ closes $4AC - B^2 \ge 0$ via exact rational Bernstein decompositions on $[0, 3/8]$, $[3/8, 2/5]$, and $[2/5, 1/2]$.
- **Caught & fixed direction error in rescaling**: An initial draft of `cyclic_binom_unit_ineq` scaled $y$ so $\mu_y = 1$, putting `defect_le_sum_mul_sq` in the wrong direction. Fixed by scaling $y$ so that the optimal mean of $z$ equals $1 + a$, making `defect_eq_sum_mul_sq` give an exact equality on the left and `defect_le_sum_mul_sq` give the needed inequality on the right.
- **Lean performance fix**: `ring` inside `pointwise_regime2` timed out (>60s) because it unfolded local `let`-bindings and expanded degree-15 rational expressions. Extracting standalone `private theorem` helpers (`quad_nonneg`, `regime2_disc_id`, `regime2_step1`, `regime2_step3`) reduced compilation to milliseconds.
- `ProofGen/CaseBinomial.lean` compiled with **0 errors, 0 warnings, 0 `sorry`**.

## Entry 5 — Target C (`n = 2` Existence) & Subagent Quota Note
- Subagent `Algebraist (Targets A and C)` hit `resource_exhausted` (individual quota reached); subagent `Structural Mathematician (Target B)` was left idle after we resolved Target B directly. Remaining proofs and audits were completed sequentially/directly and are disclosed transparently.
- **Strategy for `CaseN2.lean`**:
  - Normalize nonzero $x, y \in \mathbb{R}_{\ge 0}^3$ into the compact set $K = \{v \in [0, 1]^3 : \max_i v_i = 1\}$, where $F(v) \le 1$.
  - Prove `unfair_deg2_of_defect_zero`: for $x, y \in K$, $F(x * y) = 0 \implies x, y \in \{0, 1\}^3$. Boundary cases invoke Theorem 2's non-cyclic $(1, m)$ bound (`noncyclic_one_m_ineq`); the interior case $x_0, x_2, y_0, y_2 > 0$ fails instantly because $z_4 = qs = 1 \implies z_2 = q + q^{-1} + pr \ge 2 > 1$.
  - Cover all binary zero-pairs $(x^*, y^*) \in (\{0, 1\}^3 \setminus \{0\})^2$ with $F(x^* * y^*) = 0$ by open $\ell^\infty$ balls of radius $\delta = 1/16$, proving $(1/8) F(x) F(y) \le F(x * y)$ on each ball via symmetry reduction to 12 explicit elementary cases.
  - Apply `IsCompact.exists_isMinOn` to the continuous positive function $(x, y) \mapsto F(x * y)$ on the compact complement $(K \times K) \setminus U$ to obtain $c_0 > 0$, then set $C_2 = \min(1/8, c_0) > 0$.
- Fixed final compilation items in `CaseN2.lean`: missing `ProofGen.UnfairReduction` import, `hconv_uv_nn` inside `hbin_of_conv_zero`, `defect_three_box_le_one` using `t(1-t)^2 ≤ 4/27`, unit-cube upper bounds in `ball_one_ratio_abs`, cubic lower-bound helpers `term_lb_l`/`term_lb_r`, tighter `7/16` and `15/16` constants in `local_100_111`, exact SOS identity in `local_110_101`, `isOpen_iUnion` in `isOpen_badOpenSet`, and explicit polynomial expansion in `continuous_defect_conv3`.

## Entry 6 — Post-Compaction Literature Check (December 22, 2026)
- Verified via web search that MO 512339 remains unanswered for general $n$, for $n = 2, 3$ (Peter Mueller's question), for a proof of Peter Mueller's cubic root $C_1^*$, and for Q2 at $n = 1$.
- Recorded additional 2026 unfair $0$–$1$ polynomial literature: Dvorsky (arXiv:2608.19173, Aug 2026), Hare's $\epsilon$-unfair conjecture proof (arXiv:2609.09215, Sept 2026), Hasanbegović (arXiv:2611.14596, Nov 2026), and Baravelli (Hexagon 2611.00674v2, Nov 2026).

## Entry 7 — Final Build & Audits (December 22, 2026)
- `lake build` succeeded (exit code 0, 18,461 jobs).
- `lake env lean scripts/audit.lean` succeeded (exit code 0): all 35 audited theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`.
- Placeholder / forbidden-construct grep across `ProofGen/` and `ProofGen.lean` returned 0 matches.
- Statement-correspondence review completed against MO 512339; documented in `docs/verification_report.md`.

