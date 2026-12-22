# Sharp and Qualitative Bounds for Convolution Uniformity Defects: Partial Results on MathOverflow Question 512339

**Author**: ProofGen Autonomous Mathematical Research System  
**Date**: December 22, 2026  
**MSC (2020)**: 26D15, 11C08, 12D10, 05A20  
**Keywords**: uniformity defect, convolution inequality, unfair 0–1 polynomial conjecture, cyclic convolution, Lean 4 formalization

---

## Abstract

For a finite vector of nonnegative real numbers $v = (v_0, \dots, v_{m-1}) \in \mathbb{R}_{\ge 0}^m$, define its **uniformity defect**
$$F(v) := \left(\sum_{k=0}^{m-1} v_k\right)\left(\sum_{k=0}^{m-1} v_k^3\right) - \left(\sum_{k=0}^{m-1} v_k^2\right)^2 = \sum_{0 \le k < l < m} v_k v_l (v_k - v_l)^2 \ge 0.$$
In MathOverflow Question 512339 (June 2026), Veronica Phan asked whether for each $n \ge 1$ there exists $C_n > 0$ such that $C_n F(x) F(y) \le F(x * y)$ for all $x, y \in \mathbb{R}_{\ge 0}^{n+1}$ (non-cyclic convolution; Question 1), and similarly for cyclic convolution modulo $N$ with $x \in \mathbb{R}_{\ge 0}^{n+1}$, $y \in \mathbb{R}_{\ge 0}^N$ (Question 2). Question 1 implies the long-standing **unfair $0$–$1$ polynomial conjecture**.

We establish four rigorous results, all formalized and kernel-verified in Lean 4 (`v4.37.1`) using Mathlib without `sorry`, `native_decide`, or custom axioms (only `[propext, Classical.choice, Quot.sound]`):

1. **Theorem 1 (Exact sharp constant for non-cyclic $n = 1$)**: We prove Peter Mueller's conjecture that $C_1^* F(x) F(y) \le F(x * y)$ holds for all $x, y \in \mathbb{R}_{\ge 0}^2$, where $C_1^*$ is the unique real root of $4C^3 - 59C^2 + 362C - 1251 = 0$ ($8.4111 < C_1^* < 8.4112$), and prove exact attainment at a symmetric pair $x = y = (1, u^*)$.
2. **Theorem 2 (Exact sharp cyclic binomial inequality, all $N \ge 1$)**: We resolve Question 2 for $n = 1$ and **every** modulus $m \ge 1$ with the exact sharp constant $4$: $4 F(x) F(y) \le F_{\mathrm{cyc}}(x * y)$ for all $x \in \mathbb{R}_{\ge 0}^2$, $y \in \mathbb{R}_{\ge 0}^m$. Sharpness holds as $a \to 1^-$ on alternating vectors $y = (1, a, 1, a, \dots)$ for all even $m = 2k \ge 2$. Zero-padding immediately yields the uniform non-cyclic $(1, m)$ bound $4 F(x) F(y) \le F(x * y)$ for all $m \ge 0$.
3. **Theorem 3 (Asymptotic upper bound)**: We prove $\limsup_{n\to\infty} C_n^* \le 1$ via the explicit family $x = (1, k^{-3}, \dots, k^{-3}) \in \mathbb{R}_{\ge 0}^{k^4 + 1}$.
4. **Theorem 4 (Existence of $C_2 > 0$ for non-cyclic $n = 2$)**: We answer Peter Mueller's question on $n = 2$ by proving $\exists C > 0$ such that $C F(x) F(y) \le F(x * y)$ for all $x, y \in \mathbb{R}_{\ge 0}^3$, via a degree-2 unfair $0$–$1$ lemma, explicit local-ball bounds around all binary zero-pairs, and compactness.

The general-$n$ non-cyclic question (Question 1) remains **open**.

---

## 1. Introduction

A polynomial with coefficients in $\{0, 1\}$ is called a **$0$–$1$ (binary) polynomial**. The **unfair $0$–$1$ polynomial conjecture** (attributed to Letac, c. 1969) asserts that if a monic $0$–$1$ polynomial $C(t) \in \mathbb{R}[t]$ factors as $C(t) = A(t) B(t)$ with monic polynomials $A, B \in \mathbb{R}_{\ge 0}[t]$, then both $A$ and $B$ must themselves be $0$–$1$ polynomials. Equivalently, if two independent finitely supported nonnegative integer random variables $X, Y$ have a sum $X + Y$ that is uniform on its support, then both $X$ and $Y$ are uniform on their supports.

On June 16, 2026, Veronica Phan proposed a quantitative moment-inequality strengthening of this conjecture on MathOverflow (Question 512339 [1]). Using the uniformity defect $F(v) = (\sum v_k)(\sum v_k^3) - (\sum v_k^2)^2$, which vanishes on $\mathbb{R}_{\ge 0}^m$ if and only if all nonzero entries of $v$ are equal, she asked whether $F$ is supermultiplicative up to a degree-dependent constant $C_n > 0$ under non-cyclic discrete convolution (Question 1) and under cyclic convolution modulo $N$ (Question 2).

Shortly after the question appeared, Peter Mueller commented (June 17, 2026) asking whether $C_n > 0$ can be proved for small cases such as $n = 2$ or $n = 3$, and conjecturing that for $n = 1$ the sharp constant is the unique real root of $4C^3 - 59C^2 + 362C - 1251 = 0$ ($\approx 8.41112$). For Question 2, ArchiMa (MO answer 512453, June 19, 2026 [2]) refuted the cyclic inequality for every $n \ge 2$ and even $N > 2n + 1$, using a period-2 perturbation. Jonathan Love (comment on MO 512453, June 20, 2026 [3]) then asked whether a prime modulus $N = p$ could avoid such counterexamples; this prime-modulus variant was subsequently refuted in Zenodo record 24766581 [4] for every $n \ge 2$ and prime $p > 2n + 1$.

Noticeably, **two key regimes** remained completely open in the thread and subsequent literature:
- The **cyclic case $n = 1$** (Question 2 for all $N \ge 2$), which Veronica Phan explicitly noted was "tricky" because naive term-by-term moment expansion fails when $F(z)$ can be arbitrarily small relative to the leading terms.
- The **non-cyclic small cases**: a rigorous proof of Peter Mueller's conjectured sharp $C_1^*$, and the existence of $C_2 > 0$ for $n = 2$.

In this paper we resolve all of these open subproblems, together with the exact asymptotic upper bound $\limsup_{n\to\infty} C_n^* \le 1$, and formalize the entire body of proofs in Lean 4 + Mathlib.

---

## 2. Problem Statement

Let $m \ge 1$ and $v = (v_0, \dots, v_{m-1}) \in \mathbb{R}_{\ge 0}^m$. Define
$$F(v) := \left(\sum_{k=0}^{m-1} v_k\right)\left(\sum_{k=0}^{m-1} v_k^3\right) - \left(\sum_{k=0}^{m-1} v_k^2\right)^2.$$

For $x = (x_0, \dots, x_n) \in \mathbb{R}_{\ge 0}^{n+1}$ and $y = (y_0, \dots, y_m) \in \mathbb{R}_{\ge 0}^{m+1}$, their **non-cyclic convolution** $x * y \in \mathbb{R}_{\ge 0}^{n+m+1}$ is defined by
$$(x * y)_k := \sum_{\substack{0 \le i \le n,\, 0 \le j \le m \\ i + j = k}} x_i y_j \qquad (0 \le k \le n + m).$$

For $x = (x_0, x_1) \in \mathbb{R}_{\ge 0}^2$ and $y = (y_0, \dots, y_{m-1}) \in \mathbb{R}_{\ge 0}^m$ ($m \ge 1$), their **cyclic convolution modulo $m$** is
$$(x *_{\mathrm{cyc}} y)_k := x_0 y_k + x_1 y_{(k-1) \bmod m} \qquad (0 \le k < m).$$

- **MO 512339, Question 1 (Non-cyclic, open in general)**: For each $n \ge 1$, does there exist $C_n > 0$ such that
  $$C_n F(x) F(y) \le F(x * y) \qquad \forall x, y \in \mathbb{R}_{\ge 0}^{n+1}?$$
- **MO 512339, Question 2 (Cyclic mod $N$)**: For each $n \ge 1$ and $N > 2n + 1$, does there exist $C_n > 0$ such that
  $$C_n F(x) F(y) \le F(x *_{\mathrm{cyc}} y) \qquad \forall x \in \mathbb{R}_{\ge 0}^{n+1},\; y \in \mathbb{R}_{\ge 0}^N?$$

---

## 3. Mathematical Background

Let $P_v(t) = \sum_{k=0}^{m-1} v_k t^k \in \mathbb{R}[t]$. Then $P_{x * y}(t) = P_x(t) P_y(t)$. By the Lagrange-type identity
$$2 F(v) = \sum_{i=0}^{m-1} \sum_{j=0}^{m-1} v_i v_j (v_i - v_j)^2,$$
we have $F(v) \ge 0$ for all $v \in \mathbb{R}_{\ge 0}^m$, with $F(v) = 0$ if and only if all strictly positive entries of $v$ are equal—equivalently, $P_v$ is a nonnegative scalar multiple of a $0$–$1$ polynomial.

Consequently, if Question 1 holds with some $C_n > 0$, then for any monic $x, y \in \mathbb{R}_{\ge 0}^{n+1}$ whose product $x * y$ is binary, $F(x * y) = 0$ forces $F(x) F(y) = 0$, so at least one of $x, y$ is binary. A short downward induction on coefficients (formalized in `ProofGen/UnfairReduction.lean`, `isBinary_of_isBinary_conv_left`) then forces the other factor to be binary as well.

A second, crucial representation is the **variational moment formula**: for $v \in \mathbb{R}_{\ge 0}^m$ with $s_1(v) := \sum_k v_k > 0$ and $s_r(v) := \sum_k v_k^r$,
$$F(v) = s_1(v) \min_{\mu \in \mathbb{R}} \sum_{k=0}^{m-1} v_k (v_k - \mu)^2,$$
uniquely attained at $\mu^*(v) := s_2(v) / s_1(v)$. This identity is the backbone of our proof of Theorem 2.

---

## 4. Related Work

- **Unfair $0$–$1$ polynomial conjecture**: Krasner and Ranulac (1937) settled the classical palindromic case. Ghidelli (2022) [5] proved fairness for factors of degree $\le 4$ and for $1 + ax^2 + x^5$ ($0 < a < 1$). Hare (2025) [6] eliminated all but 975 of 7,141,686 candidate sign patterns of degree $\le 15$ and formulated the $\epsilon$-unfair conjecture, proved in September 2026 [7]. Dvorsky (August 2026) [8] ruled out $1 + ax^2 + x^k$ for all odd $k \ge 341$ (with companion work for $5 < k < 341$). Hasanbegović (November 2026) [9] proved structural fairness criteria for polynomials with large gaps. Baravelli (November 2026) [10] established the conjecture for all trinomial factors via Fourier bounds on conjugate growth.
- **MO 512339**: Veronica Phan (June 2026) [1] posed Questions 1 and 2 and noted $C_1 = 8$ numerically via WolframAlpha. Peter Mueller conjectured the cubic root $C_1^* \approx 8.41112$ and asked about $n = 2, 3$. ArchiMa (MO 512453) [2] refuted Question 2 for $n \ge 2$ and even $N > 2n + 1$. Zenodo record 24766581 [4] refuted Jonathan Love's prime-modulus variant [3] for every $n \ge 2$ and prime $p > 2n + 1$ using $x = (a, 1, a)$ with $a = \frac{1}{2\cos(\pi/p)}$ and $y_k = 1 + \varepsilon \cos\!\bigl(2\pi \frac{p-1}{2} k / p\bigr)$. (During our initial exploration we independently rediscovered this exact counterexample before checking the literature; we credit Zenodo 24766581 and claim no priority for it.)

To the best of our knowledge as of December 22, 2026, Theorems 1, 2, 3, and 4 have not previously been proved or formalized.

---

## 5. Definitions and Notation

Let $m \ge 1$. For $v \in \mathbb{R}^m$ (indexed by `Fin m` in Lean):
- $s_r(v) := \sum_{k=0}^{m-1} v_k^r$ for $r \in \{1, 2, 3\}$.
- $F(v) := s_1(v) s_3(v) - s_2(v)^2$.
- For $v \in \mathbb{R}_{\ge 0}^m$ with $s_1(v) > 0$, $\mu^*(v) := s_2(v) / s_1(v)$.
- $v$ is **binary** (`isBinary v`) if $v_k \in \{0, 1\}$ for all $k$, and a **binary multiple** (`isBinaryMultiple v`) if $\exists c \ge 0$ with $v_k \in \{0, c\}$ for all $k$.
- $K_3 := \{v \in [0, 1]^3 : v_0 = 1 \lor v_1 = 1 \lor v_2 = 1\}$ (`normCube3`).
- $P(C) := 4C^3 - 59C^2 + 362C - 1251$ (`muellerCubic`).
- $t^* > 0$ denotes the unique real root of $t^3 + t - 4 = 0$, and $C_1^* := 2t^* + 5 - \frac{2}{t^*} + \frac{4}{(t^*)^2}$.

Basic properties proved in `ProofGen/Defs.lean`:
- **Lagrange identity**: $2 F(v) = \sum_{i,j} v_i v_j (v_i - v_j)^2$, hence $F(v) \ge 0$ for $v \ge 0$.
- **Homogeneity**: $F(cv) = c^4 F(v)$ for all $c \in \mathbb{R}$.
- **Symmetry**: $F$ is invariant under reversal, cyclic shifts, and trailing zero-padding.
- **Zero locus**: For $v \ge 0$, $F(v) = 0 \iff$ all strictly positive entries of $v$ are equal $\iff$ `isBinaryMultiple v`.
- **Variational formula**: For $v \ge 0$ and any $\mu \in \mathbb{R}$, $F(v) \le s_1(v) \sum_k v_k (v_k - \mu)^2$, with equality at $\mu = \mu^*(v)$ when $s_1(v) > 0$.
- **Low-dimension formulas**: $F(x_0, x_1) = x_0 x_1 (x_0 - x_1)^2$ and $F(z_0, z_1, z_2) = z_0 z_1 (z_0 - z_1)^2 + z_0 z_2 (z_0 - z_2)^2 + z_1 z_2 (z_1 - z_2)^2$.

---

## 6. Main Theorems

**Theorem 1 (Exact sharp $n = 1$ non-cyclic bound; `ProofGen/CaseN1.lean`).**
The polynomial $P(C) = 4C^3 - 59C^2 + 362C - 1251$ is strictly increasing on $\mathbb{R}$, and $C_1^* = 2t^* + 5 - \frac{2}{t^*} + \frac{4}{(t^*)^2}$ is its unique real root, satisfying $8.4111 < C_1^* < 8.4112$. For all $x, y \in \mathbb{R}_{\ge 0}^2$,
$$C_1^* F(x) F(y) \le F(x * y).$$
Moreover, $C_1^*$ is sharp: there exists $u^* \in (0, 1)$ with $(1 - u^*)^2 / u^* = t^*$ such that $x = y = (1, u^*)$ satisfies $F(x) > 0$ and $F(x * y) = C_1^* F(x) F(y)$. In particular, $8 F(x) F(y) \le F(x * y)$ holds for all $x, y \in \mathbb{R}_{\ge 0}^2$.

**Theorem 2 (Exact sharp cyclic binomial bound & non-cyclic $(1, m)$ corollary; `ProofGen/CaseBinomial.lean`).**
For every integer $m \ge 1$, every $x \in \mathbb{R}_{\ge 0}^2$, and every $y \in \mathbb{R}_{\ge 0}^m$,
$$4 F(x) F(y) \le F(x *_{\mathrm{cyc}} y).$$
The constant $4$ is sharp for every even length $m = 2k \ge 2$: for every $\varepsilon > 0$, there exist $a \in (0, 1)$ and the alternating vector $y = (1, a, 1, a, \dots, 1, a) \in \mathbb{R}_{\ge 0}^{2k}$ with $F(1, a) > 0$, $F(y) > 0$, and
$$F\bigl((1, a) *_{\mathrm{cyc}} y\bigr) < (4 + \varepsilon) F(1, a) F(y).$$
As a corollary, for every $m \ge 0$, every $x \in \mathbb{R}_{\ge 0}^2$, and every $y \in \mathbb{R}_{\ge 0}^{m+1}$, the non-cyclic convolution satisfies
$$4 F(x) F(y) \le F(x * y).$$

**Theorem 3 (Asymptotic upper bound; `ProofGen/AsymptoticUpperBound.lean`).**
For every $C > 1$, there exists $N \in \mathbb{N}$ such that for all $n \ge N$, there exists $x \in \mathbb{R}_{\ge 0}^{n+1}$ with $F(x) > 0$ and $F(x * x) < C F(x)^2$. Consequently, $\limsup_{n\to\infty} C_n^* \le 1$.

**Theorem 4 (Existence of $C_2 > 0$ for non-cyclic $n = 2$; `ProofGen/CaseN2.lean`).**
There exists $C > 0$ such that for all $x, y \in \mathbb{R}_{\ge 0}^3$,
$$C F(x) F(y) \le F(x * y).$$

**Proposition (Reduction to the unfair $0$–$1$ polynomial conjecture; `ProofGen/UnfairReduction.lean`).**
If for some $n \ge 0$ there exists $C > 0$ such that $C F(x) F(y) \le F(x * y)$ for all $x, y \in \mathbb{R}_{\ge 0}^{n+1}$, then for any monic $x, y \in \mathbb{R}_{\ge 0}^{n+1}$ such that $x * y$ is binary, both $x$ and $y$ are binary.

---

## 7. Proof Strategy

- **Theorem 1** exploits homogeneity and reversal symmetry to reduce to $(1, a), (1, b)$ with $a, b \in (0, 1)$, applies an exact algebraic identity showing that $R(a, b) := F(x*y)/(F(x)F(y)) \ge R(\sqrt{ab}, \sqrt{ab})$, and minimizes the one-variable rational function $R(g, g) = 2t + 5 - 2/t + 4/t^2$ in $t = (1-g)^2/g > 0$ via an exact square factorization around $t^*$.
- **Theorem 2** is the methodological centerpiece. Rather than expanding $F(x *_{\mathrm{cyc}} y)$ directly—which fails because cancellation can drive $F(z)$ arbitrarily close to $0$—we construct an explicit **two-variable telescoping potential**
  $$P_a(x, y) := (1+a)(y+ax)(y+ax-1-a)^2 - t(a) x(x-1)^2 - s(a) y(y-1)^2 + b(a)\bigl((x-1)^2 - (y-1)^2\bigr) \ge 0$$
  for all $x, y \ge 0$ and $a \in [0, 1]$, with $t(a) + s(a) = 4a(1-a)^2$ and piecewise polynomial coefficients switching at $a = 1/2$. Summing cyclically cancels $b(a)((y_{k-1}-1)^2 - (y_k-1)^2)$ identically and yields the fixed-mean inequality
  $$4a(1-a)^2 \sum_k y_k (y_k - 1)^2 \le (1+a) \sum_k z_k (z_k - (1+a))^2.$$
  The decisive bridge from fixed mean to actual defect is to **rescale $y$ so that $\mu^*(z) = 1 + a$** (rather than $\mu^*(y) = 1$): then the variational formula is an **exact equality** on $F(z)$ and an upper bound on $F(y)$, aligning both inequalities in the desired direction.
- **Theorem 3** constructs a sparse-peak test vector $x = (1, k^{-3}, \dots, k^{-3})$ of length $k^4 + 1$ whose convolution has a single spike $z_0 = 1$ and tiny tail entries bounded by $2k^{-2}$.
- **Theorem 4** normalizes nonzero $x, y \in \mathbb{R}_{\ge 0}^3$ into the compact set $K_3 = \{v \in [0, 1]^3 : \max_i v_i = 1\}$, proves the exact degree-2 unfair $0$–$1$ lemma on $K_3$ (reusing Theorem 2's non-cyclic $(1, m)$ bound for boundary cases), covers all binary zero-pairs by open $\ell^\infty$ balls of radius $1/16$ on which $(1/8) F(x) F(y) \le F(x * y)$ holds by direct termwise lower bounds, and applies compactness on the remaining closed subset of $K_3 \times K_3$.

---

## 8. Complete Mathematical Proofs

### 8.1 Proof of Theorem 1 (Sharp Non-Cyclic $n = 1$)

**Step 1: Uniqueness and enclosure of $C_1^*$.**
For $x < y$,
$$P(y) - P(x) = (y - x)\bigl(4(x^2 + xy + y^2) - 59(x + y) + 362\bigr).$$
Since
$$4(x^2 + xy + y^2) - 59(x + y) + 362 = (x - y)^2 + 3\left(x + y - \frac{59}{6}\right)^2 + \frac{863}{12} > 0,$$
$P$ is strictly increasing on $\mathbb{R}$. The continuous function $f(t) = t^3 + t - 4$ satisfies $f(1) = -2 < 0 < 6 = f(2)$, so by the Intermediate Value Theorem there exists $t^* \in (1, 2)$ with $(t^*)^3 + t^* - 4 = 0$. Define $C_1^* := 2t^* + 5 - 2/t^* + 4/(t^*)^2$. Clearing denominators gives the exact polynomial identity
$$(t^*)^6 P(C_1^*) = \bigl(32(t^*)^6 + 4(t^*)^5 + 16(t^*)^4 - 108(t^*)^3 - 32(t^*)^2 + 80t^* - 64\bigr)\bigl((t^*)^3 + t^* - 4\bigr) = 0.$$
Hence $P(C_1^*) = 0$, and strict monotonicity of $P$ implies $C_1^*$ is the unique real root of $P$. Direct rational evaluation shows $P(8.4111) < 0 < P(8.4112)$, so $8.4111 < C_1^* < 8.4112$.

**Step 2: Symmetric lower bound.**
For $g > 0$, $g \ne 1$, put $t := (1-g)^2 / g > 0$. Expanding $F(1, 2g, g^2)$ directly gives
$$F(1, 2g, g^2) = \left(2t + 5 - \frac{2}{t} + \frac{4}{t^2}\right) \bigl(g(1-g)^2\bigr)^2.$$
Comparing against $C_1^*$, the numerator identity
$$(2t^3 + 5t^2 - 2t + 4)(t^*)^2 - (2(t^*)^3 + 5(t^*)^2 - 2t^* + 4)t^2 = (t - t^*)^2(2(t^*)^2 t + 4) + 2t(t - t^*)\bigl((t^*)^3 + t^* - 4\bigr)$$
reduces to $(t - t^*)^2 (2(t^*)^2 t + 4) \ge 0$, proving $C_1^* F(1, g)^2 \le F(1, 2g, g^2)$.

**Step 3: Reduction of $(0, 1)^2$ to the diagonal.**
Let $a, b \in (0, 1)$. Set $g := \sqrt{ab} \in (0, 1)$, $t := (1-g)^2 / g > 0$, $u := (a + b - 2g)/g \ge 0$ (by AM–GM), and $r := t - u = (1-a)(1-b)/g \in (0, t]$. Substituting $a + b = 2g + gu$ and $ab = g^2$ yields the exact identity
$$F(1, a+b, ab)\bigl(g(1-g)^2\bigr)^2 - F(1, 2g, g^2)\, a(1-a)^2 b(1-b)^2 = g^8 u\, Q(t, r),$$
where
$$Q(t, r) = t^2(t+2)r^2 - r(3t^2 + 2t - 4) + (2t^3 + 8t^2 + 4t) = t^3 r^2 + 2t^2\left(r - \frac{3}{4}\right)^2 + \frac{55}{8}t^2 + 2t(t^2 - r + 2) + 4r.$$
Since $r \le t$, we have $t^2 - r + 2 \ge t^2 - t + 2 = (t - \frac{1}{2})^2 + \frac{7}{4} > 0$, so every term is nonnegative and $Q(t, r) \ge 0$. Thus $C_1^* F(1, a) F(1, b) \le F(1, a+b, ab)$.

**Step 4: Mixed case, reversal, and boundary cases.**
For $a, c \in (0, 1)$,
$$F(c, 1+ac, a) - F(1, a+c, ac) = 3ac(1-a^2)(1-c^2) > 0.$$
When $0 < a < 1 < b$, set $c = b^{-1} \in (0, 1)$. By degree-4 homogeneity, $F(1, b) = b^4 F(1, c)$ and $F(1, a+b, ab) = b^4 F(c, 1+ac, a) \ge b^4 F(1, a+c, ac) \ge b^4 C_1^* F(1, a) F(1, c) = C_1^* F(1, a) F(1, b)$. The case $0 < b < 1 < a$ follows by symmetry. When $a, b > 1$, reversing and factoring out $(ab)^4$ reduces directly to $(a^{-1}, b^{-1}) \in (0, 1)^2$. Boundary cases ($x_0 = 0$, $y_0 = 0$, $a \in \{0, 1\}$, or $b \in \{0, 1\}$) give $F(x) F(y) = 0 \le F(x * y)$. Finally, scaling arbitrary $x, y \in \mathbb{R}_{\ge 0}^2$ with $x_0, y_0 > 0$ by $x_0^{-1}, y_0^{-1}$ finishes the inequality.

**Step 5: Sharpness.**
Let $u^* = \bigl((t^* + 2) - \sqrt{(t^* + 2)^2 - 4}\bigr)/2$. Since $t^* > 0$, $(t^* + 2)^2 - 4 > (t^*)^2 > 0$, so $0 < u^* < 1$ and $(u^*)^2 - (t^* + 2)u^* + 1 = 0$, i.e., $(1 - u^*)^2 / u^* = t^*$. At $t = t^*$ the factorization in Step 2 vanishes identically, giving $F((1, u^*) * (1, u^*)) = C_1^* F(1, u^*)^2$ with $F(1, u^*) > 0$. Since $C_1^* > 8.4111 > 8$, the corollary $8 F(x) F(y) \le F(x * y)$ follows immediately. $\square$

---

### 8.2 Proof of Theorem 2 (Sharp Cyclic Binomial Inequality & Non-Cyclic $(1, m)$ Corollary)

#### Step 1: Two-variable pointwise telescoping inequality

Define for $a \in [0, 1]$ and $x, y \ge 0$:
$$P_a(x, y) := (1+a)(y+ax)(y+ax-1-a)^2 - t(a)\, x(x-1)^2 - s(a)\, y(y-1)^2 + b(a)\bigl((x-1)^2 - (y-1)^2\bigr),$$
where $t(a) + s(a) = 4a(1-a)^2$ is defined piecewise at $a = 1/2$.

**Lemma 2.1 (Regime 2: $\frac{1}{2} \le a \le 1$).**
Set $t(a) = \frac{4a^2(1-a)^2}{1+a}$, $s(a) = \frac{4a(1-a)^2}{1+a}$, and $b(a) = 2a(1-a^2)$. Then $P_a(x, y) \ge 0$ for all $x, y \ge 0$.

*Proof.* If $S := x + y = 0$, then $x = y = 0$ and $P_a(0, 0) = 0$. Assume $S > 0$, and put $t := \frac{1-a}{1+a} \in [0, \frac{1}{3}]$, $u := \frac{x-y}{S} \in [-1, 1]$, and $d := x - y = Su$. First, direct expansion gives
$$\begin{aligned}
8(1+a) P_a(x, y) &= (1 + 14a^2 + a^4)(S-2)^2\bigl((1+a)S - 3(1-a)d\bigr) \\
&\quad + 2(1-a)^4(S-2)d\bigl((1+a)d - 2(1-a)\bigr) \\
&\quad + (1-a)^4\bigl((1+a)S - (1-a)d\bigr) d^2.
\end{aligned}$$
Let $K := 1 - t^2 + t^4$. Since $(1+a)^4 K = 1 + 14a^2 + a^4$ and $(1+a)t = 1 - a$, factoring out $(1+a)^5$ and substituting $d = Su$ yields
$$8(1+a) P_a(x, y) = (1+a)^5 S (A_2 S^2 + A_1 S + A_0),$$
where
$$\begin{aligned}
A_2 &= K(1 - 3tu) + t^4 u^2(3 - tu), \\
A_1 &= -4K(1 - 3tu) - 4t^4 u(u + t), \\
A_0 &= 4K(1 - 3tu) + 8t^5 u.
\end{aligned}$$
Because $0 \le t \le 1/3$ and $|u| \le 1$, we have $1 - 3tu \ge 0$, $1 - tu \ge 0$, $3 - tu \ge 0$, $1 - t^2 \ge 0$, $1 - u^2 \ge 0$, and $K = 1 - t^2 + t^4 \ge 8/9$. Thus $A_2 \ge 0$. For $A_0$: if $u \ge 0$ then both terms are nonnegative; if $u < 0$ then $1 - 3tu \ge 1$, so $4K(1-3tu) \ge 32/9$ while $8t^5 u \ge -8/243$, giving $A_0 > 0$. Finally, the discriminant satisfies the exact identity
$$4 A_2 A_0 - A_1^2 = 16 t^4 u^2 (1 - t^2)\bigl((1 - 3tu)(1 - tu) + t^4(1 - u^2)\bigr) \ge 0.$$
Hence $A_2 S^2 + A_1 S + A_0 \ge 0$ for all $S \in \mathbb{R}$, so $P_a(x, y) \ge 0$. $\square$

**Lemma 2.2 (Regime 1: $0 \le a \le \frac{1}{2}$).**
Set $t(a) = (1+a)a^3$, $s(a) = 4a(1-a)^2 - (1+a)a^3$, and $b(a) = 3a^2$. Then $P_a(x, y) \ge 0$ for all $x, y \ge 0$.

*Proof.* At $a = 0$, $P_0(x, y) = y(y-1)^2 \ge 0$. Assume $0 < a \le 1/2$. Notice that the $x^3$ term cancels identically:
$$(1+a)a^3 x^3 - t(a) x^3 = 0.$$
Hence $P_a(x, y) = A x^2 + B x + C$ is quadratic in $x$, with
$$\begin{aligned}
A &= a^2\bigl(3(1+a)y + (1-2a)\bigr), \\
B &= a B_1, \quad B_1 := 3(1+a)y^2 - 4(1+a)^2 y + (1-a)(1-2a), \\
C &= y(c_2 y^2 + c_1 y + c_0),
\end{aligned}$$
where
$$\begin{aligned}
c_2 &= 1 - 3a + 8a^2 - 3a^3 + a^4, \\
c_1 &= -2 + 4a - 21a^2 + 6a^3 - 2a^4, \\
c_0 &= 1 - a + 17a^2 - 2a^3 + a^4.
\end{aligned}$$
Clearly $A \ge 0$ for $a \in (0, 1/2]$ and $y \ge 0$. Moreover,
$$c_2 = \left(1 - \frac{3}{2}a\right)^2 + \frac{17}{4}a^2 + a^2\left(\frac{3}{2} - 3a\right) + a^3\left(\frac{13}{2} - 3a\right) + a^4 > 0,$$
and $4c_2 c_0 - c_1^2 = a^2 p_0(a)$ where $p_0(a) = 12 - 64a + 91a^2 - 16a^3 + 4a^4 + 4a^5$. Exact degree-5 Bernstein expansions verify $p_0(a) \ge 0$ on $[0, 1/2]$:
- On $[0, 3/8]$ with $a = \frac{3}{8}t$, $t \in [0, 1]$:
  $$p_0(a) = 12(1-t)^5 + 36t(1-t)^4 + \frac{2355}{64}t^2(1-t)^3 + \frac{867}{64}t^3(1-t)^2 + \frac{801}{1024}t^4(1-t) + \frac{507}{8192}t^5 \ge 0.$$
- On $[3/8, 1/2]$ with $a = \frac{3}{8} + \frac{1}{8}t$, $t \in [0, 1]$:
  $$p_0(a) = \frac{507}{8192}(1-t)^5 + \frac{311}{2048}t(1-t)^4 + \frac{311}{256}t^2(1-t)^3 + \frac{107}{32}t^3(1-t)^2 + \frac{107}{32}t^4(1-t) + \frac{9}{8}t^5 \ge 0.$$

Thus $c_2 y^2 + c_1 y + c_0 \ge 0$ and $C \ge 0$. If $B \ge 0$, then $Ax^2 + Bx + C \ge 0$ immediately. Suppose $B < 0$, so $B_1 < 0$. Note $A > 0$, because $A = 0$ forces $y = 0$ and $a = 1/2$, at which $B_1 = 0$, contradiction. Direct expansion gives
$$4AC - B^2 = a^2 (y - 1)^2 Q(a, y),$$
where
$$\begin{aligned}
Q(a, y) &= (-1 + 6a - 13a^2 + 12a^3 - 4a^4) \\
&\quad + (10 - 8a + 26a^2 - 112a^3 + 28a^4 - 8a^5)y \\
&\quad + (3 - 42a + 51a^2 + 60a^3 - 24a^4 + 12a^5)y^2.
\end{aligned}$$
Introduce the nonnegative S-lemma multiplier $\lambda(a) := (1 - 2a)(1 - a)(1 + 9a) \ge 0$. Then
$$Q(a, y) + \lambda(a) B_1 = 9a(1-2a)^2(1-a)^2 + p_1(a) y + p_2(a) y^2,$$
with
$$\begin{aligned}
p_1(a) &= 6 - 40a + 74a^2 - 8a^3 - 16a^4 - 80a^5, \\
p_2(a) &= 6 - 21a - 6a^2 + 39a^3 + 30a^4 + 12a^5.
\end{aligned}$$
Both $p_1$ and $p_2$ have strictly nonnegative rational Bernstein coefficients on $[0, 1/2]$:
- For $p_1$ on $[0, 3/8]$ ($a = \frac{3}{8}t$): coefficients $\bigl(6, 15, \frac{333}{32}, \frac{51}{64}, \frac{15}{256}, \frac{153}{2048}\bigr)$.
- For $p_1$ on $[3/8, 1/2]$ ($a = \frac{3}{8} + \frac{1}{8}t$): coefficients $\bigl(\frac{153}{2048}, \frac{245}{512}, \frac{21}{16}, \frac{49}{32}, \frac{5}{8}, 0\bigr)$.
- For $p_2$ on $[0, 3/8]$ ($a = \frac{3}{8}t$): coefficients $\bigl(6, \frac{177}{8}, \frac{885}{32}, \frac{6285}{512}, \frac{1383}{2048}, \frac{165}{8192}\bigr)$.
- For $p_2$ on $[3/8, 2/5]$ ($a = \frac{3}{8} + \frac{1}{40}t$): coefficients $\bigl(\frac{165}{8192}, \frac{639}{10240}, \frac{1173}{12800}, \frac{207}{2000}, \frac{81}{1000}, \frac{84}{3125}\bigr)$.
- For $p_2$ on $[2/5, 1/2]$ ($a = \frac{2}{5} + \frac{1}{10}t$): coefficients $\bigl(\frac{84}{3125}, \frac{87}{250}, \frac{237}{125}, \frac{159}{40}, \frac{141}{40}, \frac{9}{8}\bigr)$.

Hence $Q(a, y) + \lambda(a) B_1 \ge 0$. Since $\lambda(a) \ge 0$ and $B_1 < 0$, we get $Q(a, y) \ge -\lambda(a) B_1 \ge 0$, so $4AC - B^2 \ge 0$ and $Ax^2 + Bx + C \ge 0$ by completing the square. $\square$

*(Remark: Note that $b(a)$ is continuous at $a = 1/2$, where $b(1/2) = 3/4$ in both regimes.)*

#### Step 2: Cyclic summation and optimal-mean rescaling

Fix $m \ge 1$, $a \in [0, 1]$, and $y \in \mathbb{R}_{\ge 0}^m$, and set $z_k = y_k + a y_{(k-1) \bmod m}$. Summing $P_a(y_{k-1}, y_k) \ge 0$ over $k \in \mathbb{Z}/m\mathbb{Z}$, the telescoping term $b(a)\bigl((y_{k-1}-1)^2 - (y_k-1)^2\bigr)$ cancels to $0$ and the $t(a)$ and $s(a)$ terms combine since $t(a) + s(a) = 4a(1-a)^2$, yielding:
$$4a(1-a)^2 \sum_{k=0}^{m-1} y_k(y_k - 1)^2 \le (1+a) \sum_{k=0}^{m-1} z_k(z_k - 1 - a)^2.$$

Now suppose $y$ is nonzero (if $y = 0$, $F(y) = 0 \le F(z)$ trivially). Then $s_1(y) > 0$, $s_1(z) = (1+a)s_1(y) > 0$, and $s_2(z) > 0$, so $\mu^*(z) = s_2(z)/s_1(z) > 0$. Set $c := (1+a)/\mu^*(z) > 0$ and $w := c y$, so $z_w := (1, a) *_{\mathrm{cyc}} w = c z$ satisfies $\mu^*(z_w) = 1 + a$ and $s_1(z_w) = (1+a) s_1(w)$. Then:
$$\begin{aligned}
4 F(1, a) F(w) &= 4a(1-a)^2 F(w) \\
&\le 4a(1-a)^2 s_1(w) \sum_{k=0}^{m-1} w_k(w_k - 1)^2 \qquad\text{(variational upper bound at $\mu = 1$)} \\
&\le s_1(w)(1+a) \sum_{k=0}^{m-1} (z_w)_k\bigl((z_w)_k - (1+a)\bigr)^2 \qquad\text{(fixed-mean cyclic inequality)} \\
&= s_1(z_w) \sum_{k=0}^{m-1} (z_w)_k\bigl((z_w)_k - \mu^*(z_w)\bigr)^2 = F(z_w) \qquad\text{(variational equality)}.
\end{aligned}$$
Dividing both sides by $c^4 > 0$ yields $4 F(1, a) F(y) \le F(z)$.

#### Step 3: General $x \in \mathbb{R}_{\ge 0}^2$, sharpness, and non-cyclic corollary

For general $x = (x_0, x_1) \in \mathbb{R}_{\ge 0}^2$: if $x_0 = 0$ or $x_1 = 0$, then $F(x) = 0 \le F(z)$. If $0 < x_1 \le x_0$, factor out $x_0$ and apply Step 2 with $a = x_1/x_0 \in (0, 1]$. If $0 < x_0 < x_1$, reverse $y$ via $y^{\mathrm{rev}}_k := y_{(-k)\bmod m}$ (preserving $F(y)$ and reducing to $a = x_0/x_1 \in (0, 1]$ after the bijection $k \mapsto (1-k)\bmod m$ on $z$).

For sharpness at even $m = 2k \ge 2$, any $2$-periodic vector $(p, q, p, q, \dots)$ of length $2k$ has $F = k^2 pq (p-q)^2$. Taking $y = (1, a, 1, a, \dots)$ gives $z = (1+a^2, 2a, 1+a^2, 2a, \dots)$, hence
$$\frac{F(z)}{F(1, a) F(y)} = \frac{k^2 (1+a^2)(2a)(1-a)^4}{a(1-a)^2 \cdot k^2 a(1-a)^2} = \frac{2(1+a^2)}{a} = 4 + \frac{2(1-a)^2}{a}.$$
Setting $a = 1 - \min(1/4, \varepsilon/4) \in (0, 1)$ gives $\frac{2(1+a^2)}{a} < 4 + \varepsilon$.

Finally, for any $m \ge 0$, $x \in \mathbb{R}_{\ge 0}^2$, and $y \in \mathbb{R}_{\ge 0}^{m+1}$, appending a single trailing zero to obtain $\tilde{y} = (y_0, \dots, y_m, 0) \in \mathbb{R}_{\ge 0}^{m+2}$ satisfies $F(\tilde{y}) = F(y)$ and identifies $x *_{\mathrm{cyc}} \tilde{y}$ identically with the non-cyclic convolution $x * y \in \mathbb{R}_{\ge 0}^{m+2}$, giving $4 F(x) F(y) \le F(x * y)$. $\square$

---

### 8.3 Proof of Theorem 3 (Asymptotic Upper Bound $\limsup_{n\to\infty} C_n^* \le 1$)

Let $k \ge 3$ and set $n = k^4$. Define $x \in \mathbb{R}_{\ge 0}^{n+1}$ by $x_0 = 1$ and $x_i = k^{-3}$ for $1 \le i \le k^4$. Direct summation gives
$$s_1(x) = 1 + k, \qquad s_2(x) = 1 + k^{-2}, \qquad s_3(x) = 1 + k^{-5},$$
and hence
$$F(x) = (1 + k)(1 + k^{-5}) - (1 + k^{-2})^2 = k(1 - k^{-3})^2 > 0.$$
Let $z = x * x \in \mathbb{R}_{\ge 0}^{2k^4 + 1}$. Clearly $z_0 = 1$ and $s_1(z) = s_1(x)^2 = (1 + k)^2$, so $\sum_{r \ge 1} z_r = k^2 + 2k$. For every $r \ge 1$, the pair $(0, r)$ and $(r, 0)$ contribute at most $2k^{-3}$, while pairs $(i, j)$ with $i, j \ge 1$ number at most $k^4$ and each contributes $k^{-6}$, contributing at most $k^4 \cdot k^{-6} = k^{-2}$. Thus
$$0 \le z_r \le 2k^{-3} + k^{-2} \le 2k^{-2} \qquad (r \ge 1).$$
Consequently,
$$s_3(z) \le 1 + (2k^{-2})^2 \sum_{r \ge 1} z_r = 1 + 4k^{-4}(k^2 + 2k) \le 1 + 8k^{-2},$$
while $s_2(z) \ge z_0^2 = 1$. Therefore
$$F(z) = s_1(z) s_3(z) - s_2(z)^2 \le (1 + k)^2(1 + 8k^{-2}) - 1 \le k^2 + 8k.$$
By Bernoulli's inequality, $F(x)^2 = k^2(1 - k^{-3})^4 \ge k^2(1 - 4k^{-3}) = k^2 - 4k^{-1}$. Given any $C > 1$, let $\varepsilon = C - 1 > 0$ and choose an integer $k > \max(3, 20/\varepsilon)$. Then $\varepsilon k^2 > 20k$ and $4(1+\varepsilon)k^{-1} \le 4 + 4\varepsilon \le \frac{4}{9}\varepsilon k^2$, so
$$F(z) \le k^2 + 8k < (1 + \varepsilon)(k^2 - 4k^{-1}) \le C F(x)^2.$$
Padding $x$ with $n - k^4$ trailing zeros preserves both $F(x)$ and $F(x * x)$ for every $n \ge k^4$. $\square$

---

### 8.4 Proof of Theorem 4 (Existence of $C_2 > 0$ for Non-Cyclic $n = 2$)

Let $K_3 := \{v \in [0, 1]^3 : v_0 = 1 \lor v_1 = 1 \lor v_2 = 1\}$. Any nonzero $x, y \in \mathbb{R}_{\ge 0}^3$ can be rescaled by $(\max_i x_i)^{-1}$ and $(\max_j y_j)^{-1}$ into $K_3$ without changing the ratio $F(x*y)/(F(x)F(y))$ by degree-4 homogeneity. Also, $F(v) \le 1$ for every $v \in K_3$ (proved by bounding the three pairwise terms of $F(1, a, b)$ for $a, b \in [0, 1]$).

**Step 1: Degree-2 unfair $0$–$1$ lemma on $K_3$.**
If $x, y \in K_3$ satisfy $F(x * y) = 0$, then both $x$ and $y$ are binary. Indeed:
- If $x_0 = 0$ or $x_2 = 0$, then $x$ has effective length $2$, so Theorem 2's non-cyclic $(1, m)$ bound gives $4 F(x) F(y) \le F(x * y) = 0$, hence $F(x) = 0$ or $F(y) = 0$. Since $x, y \in K_3$, the vanishing factor is binary; then the other factor is forced binary by `isBinary_of_isBinary_conv_left` (after normalizing the common positive entry of $x * y$ to $1$ using the extreme nonzero indices).
- Symmetrically if $y_0 = 0$ or $y_2 = 0$.
- In the interior case $x_0, x_2, y_0, y_2 > 0$, write $x = (1, p, q)$ or $(q, p, 1)$ (Wait: scaling into $K_3$ ensures $\max x_i = \max y_j = 1$, and all entries of $x*y$ equal a single constant $c > 0$). Then $z_0 = x_0 y_0 = c$, $z_4 = x_2 y_2 = c$, and $z_2 = x_0 y_2 + x_1 y_1 + x_2 y_0 = c$. By AM–GM,
  $$c = z_2 \ge x_0 y_2 + x_2 y_0 \ge 2\sqrt{x_0 y_2 x_2 y_0} = 2\sqrt{z_0 z_4} = 2c,$$
  contradicting $c > 0$!

**Step 2: Local-ball lower bounds around binary zero-pairs.**
There are $2^3 - 1 = 7$ nonzero binary vectors in $K_3$, forming $49$ ordered pairs, of which $15$ have $F(e_1 * e_2) > 0$ and $34$ ordered pairs ($20$ unordered pairs) satisfy $F(e_1 * e_2) = 0$. Up to commutativity $(x, y) \mapsto (y, x)$ and reversal $(x, y) \mapsto (\mathrm{rev}(x), \mathrm{rev}(y))$, all $34$ zero-pairs reduce to $12$ canonical cases:
$$(100,100),\; (100,010),\; (100,110),\; (100,101),\; (100,111),\; (010,010),$$
$$(010,110),\; (010,101),\; (010,111),\; (110,101),\; (100,001),\; (100,011).$$
Let $B_{1/16}(e) := \{v \in \mathbb{R}^3 : |v_i - e_i| < 1/16 \text{ for all } i\}$. For each of the 12 canonical pairs $(e_1, e_2)$ and every $(x, y) \in (K_3 \cap B_{1/16}(e_1)) \times (K_3 \cap B_{1/16}(e_2))$, we establish the explicit uniform bound
$$\frac{1}{8} F(x) F(y) \le F(x * y)$$
directly by upper-bounding $F(x)$ and $F(y)$ in terms of the small coordinates (using `defect_three_small_le` and `defect_three_near110_le`) and lower-bounding $F(x * y)$ via selected nonnegative pairwise terms $z_k z_l (z_k - z_l)^2$.

**Step 3: Compactness.**
Let $U \subseteq \mathbb{R}^3 \times \mathbb{R}^3$ be the finite union of open products $B_{1/16}(e_1) \times B_{1/16}(e_2)$ over all binary zero-pairs $(e_1, e_2)$. Then $U$ is open, $K_3 \times K_3$ is compact, so $M := (K_3 \times K_3) \setminus U$ is compact. By Step 1, the continuous function $(x, y) \mapsto F(x * y)$ is strictly positive everywhere on $M$. By the extreme value theorem, there exists $c_0 > 0$ such that $F(x * y) \ge c_0$ on $M$ (taking $c_0 = 1$ if $M = \emptyset$). Setting $C := \min(1/8, c_0) > 0$:
- On $(K_3 \times K_3) \cap U$, Step 2 gives $C F(x) F(y) \le \frac{1}{8} F(x) F(y) \le F(x * y)$.
- On $M$, since $F(x), F(y) \le 1$, we have $C F(x) F(y) \le C \le c_0 \le F(x * y)$.
Homogeneity completes the proof for all $x, y \in \mathbb{R}_{\ge 0}^3$. $\square$

---

## 9. Formal Verification Methodology

All proofs are formalized in Lean 4 (`v4.37.1`) with Mathlib (`v4.37.1`, rev `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`). We prohibit `sorry`, `admit`, `oops`, custom `axiom`, `unsafe`, `believe_me`, and `native_decide`. Every algebraic identity is checked directly by the Lean kernel via `ring`, `field_simp`, `linarith`, `nlinarith`, and `linear_combination`, and every Bernstein certificate uses exact rational arithmetic over `ℝ`.

To keep Lean's elaborator fast and deterministic on degree-15 rational identities in `CaseBinomial.lean`, local `let`-bound expressions were factored out into standalone universally quantified `private theorem` helpers (`quad_nonneg`, `regime2_disc_id`, `regime2_step1`, `regime2_step3`), avoiding repeated unfolding during `ring`.

*(Exact build commands, exit codes, `#print axioms` outputs, and placeholder audit results are recorded in `docs/verification_report.md`.)*

---

## 10. Novelty Discussion

- **Theorem 1** proves Peter Mueller's June 17, 2026 conjecture on MO 512339, which had no published proof or answer on the thread.
- **Theorem 2** resolves Question 2 of MO 512339 for $n = 1$ and all $N \ge 1$ with the exact sharp constant $4$, contrasting sharply with the failure of Question 2 for all $n \ge 2$ at even $N$ (ArchiMa) and prime $p > 2n + 1$ (Zenodo 24766581). It also gives the first uniform-in-$m$ non-cyclic $(1, m)$ bound.
- **Theorem 3** establishes that the optimal constants $C_n^*$ cannot stay bounded above $1$ asymptotically ($\limsup_{n\to\infty} C_n^* \le 1$).
- **Theorem 4** answers Peter Mueller's unanswered question about the existence of $C_2 > 0$.
- **Non-novelty disclaimer**: The prime-modulus counterexample to Jonathan Love's comment (for $n \ge 2$) was already established in Zenodo 24766581 and is explicitly credited there.

---

## 11. Limitations

1. **General $n$ remains open**: MO 512339 Question 1 for arbitrary $n \ge 3$ implies the open unfair $0$–$1$ polynomial conjecture and is not resolved here.
2. **Non-constructive constant in Theorem 4**: While Theorem 4 proves $\exists C_2 > 0$ rigorously, the compactness argument does not produce an explicit numerical lower bound for $C_2$ (numerical exploration suggests $C_2^* \approx 4.93364$).
3. **Subagent quota**: During Phase IV/IX, one algebra subagent hit individual quota exhaustion; subsequent work and statement/novelty audits were executed sequentially and verified directly via Lean's kernel and web search.
4. **Module-system warning**: Lean 4.37.1 emits a benign package-style warning advising `module` when importing Mathlib into non-module files. This does not affect soundness or axioms.
5. **Formal verification scope**: Kernel acceptance establishes correctness of the formalized theorems under Lean's documented trust base (`propext`, `Classical.choice`, `Quot.sound`). It does not mechanically establish novelty or open status.

---

## 12. References

1. V. Phan, *An inequality related to the unfair 0-1 polynomial conjecture*, MathOverflow Question 512339 (2026-06-16), https://mathoverflow.net/questions/512339/an-inequality-related-to-the-unfair-0-1-polynomial-conjecture.
2. ArchiMa, Answer 512453 to MathOverflow Question 512339 (2026-06-19).
3. J. Love, Comment 1337319 on Answer 512453 to MathOverflow Question 512339 (2026-06-20).
4. *The cyclic convolution defect can vanish at prime modulus*, Zenodo record 24766581 (2026), https://zenodo.org/records/24766581/files/The%20cyclic%20convolution%20defect%20can%20vanish%20at%20prime%20modulus.pdf?download=1.
5. M. Ghidelli, *On the unfair 0-1 polynomial conjecture*, arXiv:2209.09843 (2022).
6. K. G. Hare, *Computational progress on the unfair 0–1 polynomial conjecture*, Experiment. Math. (2025), arXiv:2307.07363.
7. *A proof of Hare's $\epsilon$-unfair conjecture*, arXiv:2609.09215 (2026-09-06).
8. Dvorsky, *The Unfair 0-1 Polynomial Problem and High-Degree Trinomials*, arXiv:2608.19173 (2026-08-19).
9. E. Hasanbegović, *Structural Results on the Unfair 0-1 Polynomial Conjecture*, arXiv:2611.14596 (2026-11-10).
10. A. Baravelli (dir.), *The Unfair 0–1 Polynomial Conjecture for Trinomial Factors*, Hexagon 2611.00674v2 (2026-11-20).
