# Phase 32 (S3) — Moving-Split Red Team: $Y(X)=X/4$ Split, CS Bound, and TopBlockHyp Logic

Scope: base-4 (`Four`) track audited in full; base-2 (`Two`) analogues are
token-identical. Deliverable: this file only. **No Lean files in the repo
were edited and no `lake build` was run** (per brief). Scratch Lean lives
outside the repo at
`C:\Users\davea\AppData\Local\Temp\opencode\phase32_s3_scratch.lean`
(importing `ProofGen.Erdos479.Phase31Dyadic`), run as
`lake env lean phase32_s3_scratch.lean` from the repo root: **exit code 0**,
no errors/warnings. `#print axioms` on every scratch theorem below:
`[propext, Classical.choice, Quot.sound]` only — no `sorryAx`, no custom
axioms. A second scratch file (`phase32_s3_probe.lean`, `#check`s only)
also exited 0. These are compile evidence for names/signatures/proof
shapes, not project proof claims.

Notation: $S(X)=$ `smallMovingSumFour k X`, $T(X)=$ `topMovingSumFour k X`,
$D(X)=\nu\mathrm{Sum}(X)-\mathrm{Main}(X)$, $A=$ `HTADFour k`
($D=o(\mathrm{Main})$), $B:=$ "$S=o(\mathrm{Main})$",
$T\!p:=$ `TopBlockHypFour k` ($T=o(\mathrm{Main})$),
$C(X):=\#\{p\ \mathrm{adm},\ p\le X,\ d_p\le X/4\}\cdot
\sum_{p\ \mathrm{small}}\mathrm{pairs}_p$ (the CS product),
$\mathrm{CSH}:=$ `SmallMovingBoundHypFour k` ($C=o(\mathrm{Main}^2)$),
$d_p=$ `ordFour p`.

## Verdict up front

| # | Item | Verdict |
|---|---|---|
| 1a | Real CS `(Σf)² ≤ card · Σf²` (`sq_sum_le_card_mul_sum_sq`) | **PASS — compiled** (§1.1). Root-namespace name and implicit `{s} {f}` confirmed by `#check`; import via `Mathlib.Algebra.Order.Chebyshev` (already `public import`ed in `Phase26LSQ.lean:4`). |
| 1b | Concrete CS bound $\lVert S\rVert^2\le C(X)$ via `defectSqFour_term_le` + `Complex.norm_real` | **PASS — compiled** (§1.2, `smallMovingSumFour_sq_le`). The $\mathbb C$-cast/real-norm conversion in the brief is correct. |
| 1c | Sqrt transfer: $\lVert S\rVert^2\le C$, $C=o(\mathrm{Main}^2)\Rightarrow S=o(\mathrm{Main})$ | **PASS — compiled twice over**: generic lemma `isLittleO_of_sq_le` in scratch (§1.3), and the lead's repaired inline proofs in `Phase32TopBlock.lean` (exit 0 at the 01:22 snapshot, §4.2). `Real.le_sqrt`/`Real.sqrt_le_left` signatures confirmed. (Intermediate snapshots at 01:19–01:21 failed on exactly the norm-stripping steps; §4.2 records the pitfalls — still live warnings for anyone editing those proofs.) |
| 2 | `SmallMovingBoundHypFour` (CS route) | **HEURISTICALLY FALSE — dead route** (§2). Truncated Phase 31 lower bound already gives $C(X)\ge8.5\times10^7$ at $(k,X)=(36,10^6)$ vs $(\log X)^2\approx191$; rescue would need $\mathrm{Main}(10^6)\ge9208$ ($1769\times\mathrm{Main}_Q$). Overshoot is at least the brief's $\asymp X/\log X$ factor over $\mathrm{Main}^2$, and $\asymp X^2/\mathrm{polylog}$ under the standard random model. Falsity is heuristic, not a theorem (no upper bound for $\mathrm{Main}$, density, or $\omega$-averages is available in-repo). CSH $\Rightarrow B$ is a true implication with a (heuristically) false hypothesis — it does **not** make $B$ false. |
| 3 | `TopBlockHypFour` logic | **Brief's equivalence is wrong as stated** (§3). $A\iff(B\land T\!p)$ is **false** ($\Leftarrow$ only; countermodel $S=\mathrm{Main},T=-\mathrm{Main}$). Correct: $(B\land T\!p)\iff(A\land B)\iff(A\land T\!p)$; $T\!p\iff A$ **under assumption $B$** (hence under CSH). HT-AD alone does **not** imply TopBlockHyp. Moving split buys nothing without an independent proof of $B$ or $T\!p$ — unlike Phase 30's fixed-$Y$ split, neither side is free here. |

Net: the moving-split *bookkeeping* (identity, CS bound, sqrt transfer,
$B\land T\!p\Rightarrow A$, $\mathrm{CSH}\Rightarrow B$) is formally sound
(§1c repairs confirmed in the 01:22 snapshot, §4.2). But the package's only offered route to
$B$ is CSH, which is heuristically false by orders of magnitude, and
$T\!p$ is HT-AD-strength given $B$. **Do not present
`HTADFour_of_top_small` as progress toward HT-AD**: all HT-AD content
remains in ($B$ via a non-CS mechanism) plus $T\!p$.

---

## 1. Generic pieces — scratch-compiled

### 1.1 (a) Real Cauchy–Schwarz

`#check @sq_sum_le_card_mul_sum_sq` (probe file, exit 0):

```lean
@sq_sum_le_card_mul_sum_sq : ∀ {ι : Type u_1} {α : Type u_2} [inst : Semiring α] [inst_1 : LinearOrder α]
  [IsStrictOrderedRing α] [ExistsAddOfLE α] {s : Finset ι} {f : ι → α},
  (∑ i ∈ s, f i) ^ 2 ≤ ↑s.card * ∑ i ∈ s, f i ^ 2
```

Root namespace, `s` and `f` implicit. Compiled scratch wrapper:

```lean
theorem cs_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 :=
  sq_sum_le_card_mul_sum_sq (s := s) (f := f)
```

Precedent in-repo: `Phase26LSQ.lean:340-341` applies it to `(D i).re`,
`(D i).im`. Pitfall: it bounds $(\sum f)^2$, **not** $\lVert\sum f\rVert^2$;
for real $f$ one `rw [Real.norm_eq_abs, sq_abs]` first (compiled, §1.2).

### 1.2 Concrete CS bound for the moving small sum

Compiled verbatim in scratch (names inside `namespace ScratchS3`, importing
`Phase31Dyadic`; `defectSqFour_term_le` is `Phase26LSQ.lean:368-370`:
$\lVert((\nu_p-\mathrm{main}_p:\mathbb R):\mathbb C)\rVert^2\le\mathrm{pairs}_p$):

```lean
theorem smallMovingSumFour_sq_le (k : ℤ) (X : ℕ) :
    ‖smallMovingSumFour k X‖ ^ 2 ≤
      (((admLeFour k X).filter (fun p => ordFour p ≤ X / 4)).card : ℝ) *
        PairsSumSmallFour k X := by
  unfold smallMovingSumFour PairsSumSmallFour
  have hCS := sq_sum_le_card_mul_sum_sq (s := (admLeFour k X).filter (fun p => ordFour p ≤ X / 4))
    (f := fun p => ((nuFour k p : ℝ) - mainTermFour k p))
  rw [Real.norm_eq_abs, sq_abs]
  refine le_trans hCS ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro p hp
  have hpAdm := (mem_admLeFour_iff.mp (Finset.mem_filter.mp hp).1).2
  have h := defectSqFour_term_le hpAdm
  rw [Complex.norm_real] at h
  calc ((nuFour k p : ℝ) - mainTermFour k p) ^ 2
      = |(nuFour k p : ℝ) - mainTermFour k p| ^ 2 := by rw [sq_abs]
    _ ≤ (pairsCardFour k p : ℝ) := h
```

Checks: `Complex.norm_real : ∀ (r : ℝ), ‖↑r‖ = ‖r‖` (`#check`-verified);
after it, $h$ is $\lVert\nu_p-\mathrm{main}_p\rVert_\mathbb R^2\le\mathrm{pairs}_p$,
and $\lVert\cdot\rVert_\mathbb R^2=|\cdot|^2=(\cdot)^2$. Admissibility of
$p$ comes from the filter membership via `mem_admLeFour_iff`
(`Phase15HDBridge.lean:108-110`). The card factor's nonnegativity is
`positivity` on the cast. **The brief's CS step is correct.**

Split identity (compiled, `small_add_topMovingFour`): the proof is
Phase 30's two-liner,
`unfold …; rw [← Finset.sum_sub_distrib, Finset.sum_filter_add_sum_filter_not]`.
`Finset.sum_filter_add_sum_filter_not` signature (`#check`-verified) takes
explicit `(s) (p) (f)` plus `[DecidablePred p] [∀ x, Decidable ¬p x]`;
`open Classical` (present in `Phase32TopBlock.lean:34`) discharges these,
and for `ordFour p ≤ X/4` the instances exist anyway. The $X$-dependence
of the predicate is harmless: the identity is pointwise in $X$
(`funext X`), then `IsLittleO.add/sub` act on functions. **PASS.**

### 1.3 (b) Sqrt transfer — generic lemma (compiled)

`#check` outputs:

```lean
@Real.le_sqrt : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (x ≤ √y ↔ x ^ 2 ≤ y)
@Real.sqrt_le_left : ∀ {x y : ℝ}, 0 ≤ y → (√x ≤ y ↔ x ≤ y ^ 2)
```

Compiled generic form (the `isLittleO_iff` goal is
$\lVert f\rVert\le c\lVert g\rVert$, so $\lVert g X\rVert$ must be rewritten
to $g{X}$ via `g ≥ 0` *before* `Real.sqrt_le_left` applies — this is
exactly where the intermediate snapshot inline proofs broke, §4.2):

```lean
theorem isLittleO_of_sq_le {f C g : ℕ → ℝ}
    (hg : ∀ X, 0 ≤ g X)
    (hCnn : ∀ᶠ X : ℕ in Filter.atTop, 0 ≤ C X)
    (hCS : ∀ᶠ X : ℕ in Filter.atTop, ‖f X‖ ^ 2 ≤ C X)
    (hC : Asymptotics.IsLittleO Filter.atTop C (fun X => (g X) ^ 2)) :
    Asymptotics.IsLittleO Filter.atTop f g := by
  rw [Asymptotics.isLittleO_iff] at hC ⊢
  intro c hc
  filter_upwards [hC (show (0:ℝ) < c ^ 2 by positivity), hCS, hCnn] with X hX hXcs hXnn
  have hsqrt : ‖f X‖ ≤ Real.sqrt (C X) :=
    (Real.le_sqrt (norm_nonneg _) hXnn).mpr hXcs
  refine le_trans hsqrt ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hg X)]
  rw [Real.sqrt_le_left (mul_nonneg hc.le (hg X))]
  have hCeq : C X ≤ c ^ 2 * (g X) ^ 2 := by
    have h1 : ‖C X‖ ≤ c ^ 2 * ‖(g X) ^ 2‖ := hX
    rw [Real.norm_eq_abs, abs_of_nonneg hXnn,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (g X) ^ 2)] at h1
    exact h1
  calc C X ≤ c ^ 2 * (g X) ^ 2 := hCeq
    _ = (c * g X) ^ 2 := by ring
```

Hypotheses audit for the concrete instance: `g = mainFour k ≥ 0`
(`mainFour_nonneg`, `Phase15HDBridge.lean` chain ✓);
$C\ge0$ everywhere (card cast $\ge0$ times a sum of casts:
`Finset.sum_nonneg … positivity` ✓); CS bound holds for all $X$ (§1.2 ✓).
The concrete corollary `smallMovingSumFour_isLittleO_of_bound` was
compiled in scratch as a 6-line `apply isLittleO_of_sq_le …` (code in §4.3).
**CSH ⟹ B is true.** Note the converse is false in general (§3, CM5):
$B\nRightarrow\mathrm{CSH}$ — CSH is a *sufficient, stronger-than-needed*
condition, which is precisely why its heuristic falsity (§2) does not
touch the plausibility of $B$.

---

## 2. SmallMovingBoundHyp is heuristically false (CS route dead)

### 2.1 Lower-bound chain for $C(X)$ (heuristic inputs flagged)

(C1) *Diagonal:* $\mathrm{pairs}_p\ge\omega_p$, since $q\mapsto(q,q)$
injects `bigPrimeDivsFour k p` into the collision filter defining
`pairsCardFour` (`Phase26LSQ.lean:244-246`). Elementary; **no such lemma
exists in-repo yet** (grep: only the `OffDiag*` uses of
$\mathrm{pairs}_p-\omega_p$). Hence
$\sum_{\mathrm{small}}\mathrm{pairs}_p\ge\sum_{\mathrm{small}}\omega_p
\ge\sum_{\mathrm{small}}\omega_p^{Q}$ for any truncation $Q$
($\omega_p^Q\le\omega_p$ termwise).
(A stronger bound $\mathrm{pairs}_p\ge\omega_p^2/\varphi(d_p)$ by
collision convexity over the $\varphi(d_p)$ unit classes is available
heuristically but unnecessary.)

(C2) *Card_small is a positive fraction of adm:* Phase 31 dyadic blocks
(`research/phase31/computational/phase31_dyadic.json`) bracket
$\#\mathrm{small}$ at $X=10^6$, $Y=250000$ between the fully-inside blocks
($2^{j+1}-1\le Y$, i.e. $j\le16$) and those plus the straddler $j=17$:

| $k$ | adm$_ {10^6}$ | card_small $\in$ | fraction | $\sum_{\mathrm{small}}\omega^{Q=10^7}\in$ | $C_{\mathrm{lb}}=$card$_{\mathrm{lb}}\cdot\omega_{\mathrm{lb}}$ | $C_{\mathrm{lb}}/\mathrm{Main}_Q^2$ | $C_{\mathrm{lb}}/(\log X)^2$ |
|---|---|---|---|---|---|---|---|
| 36 | 31267 | [11614, 19399] | 37–62% | [7301, 10674] | $8.48\times10^7$ | $3.1\times10^6$ | $4.4\times10^5$ |
| 18 | 15296 | [6064, 10149] | 40–66% | [1924, 2765] | $1.17\times10^7$ | $5.3\times10^6$ | $6.1\times10^4$ |
| 10 | 17139 | [6224, 10521] | 36–61% | [2042, 2976] | $1.27\times10^7$ | $3.6\times10^6$ | $6.7\times10^4$ |

Here $C_{\mathrm{lb}}\le C^{\mathrm{true}}(X)$ rigorously *as a lower
bound for the numerator*: both factors are lower bounds
(card$_{\mathrm{lb}}\le$card_small; $\sum_{j\le16}\omega_j^Q\le
\sum_{\mathrm{small}}\omega_p\le\sum_{\mathrm{small}}\mathrm{pairs}_p$)
and both are $\ge0$. adm counts are exact (not truncated); only
$\omega^Q$, $\mathrm{Main}_Q$ are truncated. On the diagonal
$Q_X=\min(10X,10^7)$, $C_{\mathrm{lb}}(X)/(\log X)^2$ for $k=36$ grows
$10.9\to661\to5.5\times10^3\to1.6\times10^4\to4.7\times10^4\to
1.5\times10^5\to4.4\times10^5$ over
$X=10^3,10^4,5\times10^4,10^5,2\times10^5,5\times10^5,10^6$ —
i.e. $C_{\mathrm{lb}}\asymp\mathrm{card}^2\cdot\mathrm{avg}\,\omega^Q$
with diag avg $\omega^Q_{\mathrm{small}}\approx0.63$ ($k{=}36$),
$0.32$ ($k{=}18,10$) at the corner, stable-to-slowly-varying along the
diagonal.

(C3) *Main is polylog (heuristic):* $\mathrm{Main}(X)=\sum_p\omega_p/\varphi(d_p)$
is $\gtrsim\sum 1/\varphi(d_p)\gtrsim\sum1/p\asymp\log\log X$ in the
project's ABC regime (`Phase20AbcBridge.lean:233-240`), and heuristically
$\asymp\sum_{\mathrm{adm}}(\log p)/p\asymp\delta_k\log X$ if
$\omega_p\asymp\log p$ on average. Either way $\mathrm{Main}^2$ is
polylogarithmic. **No upper bound for Main is proved anywhere in-repo** —
this is the one genuinely heuristic input.

(C4) *Direction-of-truncation caveat (load-bearing):* $\mathrm{Main}_Q\le
\mathrm{Main}^{\mathrm{true}}$, so $C_{\mathrm{lb}}/\mathrm{Main}_Q^2$ is
**not** a lower bound for $C^{\mathrm{true}}/\mathrm{Main}^{\mathrm{true}\,2}$.
The correct rescue formulation: CSH (even its $O(\cdot)$ weakening
$C\le\mathrm{Main}^2$) would require
$\mathrm{Main}^{\mathrm{true}}(10^6)\ge\sqrt{C_{\mathrm{lb}}}=$
**9208 / 3416 / 3565** for $k=36/18/10$ — i.e. $1769$–$2298\times$
$\mathrm{Main}_Q$, average $\mathrm{main}_p\ge0.21$–$0.29$ per admissible
prime, vs heuristic average $(\log X)^2/X\approx1.9\times10^{-4}$ at
$X=10^6$. The truncated data alone do not *logically* exclude this
($\mathrm{Main}^{\mathrm{true}}$ is only lower-bounded in the data);
under (C3) it is excluded by $\sim10^3$ in Main, $\sim10^6$ in
$\mathrm{Main}^2$.

### 2.2 Magnitude verdict

Combining (C1)–(C3) in the standard random model ($\omega_p\asymp\log p$,
$\varphi(d_p)\asymp d_p$, adm density $\delta_k>0$,
$\mathrm{card}_{\mathrm{small}}\asymp\theta\,\delta_k X/\log X$,
$\theta\approx0.4$–$0.6$ observed):
$C(X)\asymp\mathrm{card}_{\mathrm{small}}\cdot\sum_{\mathrm{small}}\omega_p
\asymp (X/\log X)^2\cdot\mathrm{polylog}$, so
$C/\mathrm{Main}^2\asymp X^2/\mathrm{polylog}\gg X/\log X$.
The brief's "false by $\asymp X/\log X\times\mathrm{Main}^2$" is thus
**confirmed and in fact conservative** — at the corner,
$C_{\mathrm{lb}}/\mathrm{Main}_Q^2$ already exceeds $X/\log X$ by a
factor $43$–$73$ (table above), and that comparison *understates*
$C^{\mathrm{true}}$ (true $\omega_p$ exceeds $\omega_p^Q$ by the
missing-tail factor $\asymp\log p$ per term, Phase 31 caveat 2) while
$\mathrm{Main}^{\mathrm{true}}$ exceeds $\mathrm{Main}_Q$ by the same
per-term factor — the extra `card_small` factor in $C$ is what cannot
be rescued. Even the ultra-conservative model $\omega_p\approx1$ gives
$C\asymp(X/\log X)^2$ vs $\mathrm{Main}^2\asymp(\log\log X)^2$.

**Verdict: `SmallMovingBoundHypFour` is heuristically false; the CS
route to $B$ is dead.** This is a heuristic verdict (inputs C3 +
density/order-distribution heuristics are unproved), but the margin
($\ge10^4$ already against $(\log X)^2$ at $X=10^6$ from a *truncated*
lower bound, growing $\asymp X^2/\log^2 X$) leaves no plausible rescue.
Keep CSH formalized only as the exact CS-route requirement, explicitly
labelled heuristically false (as `Phase32TopBlock.lean:121-122` does).

---

## 3. TopBlockHyp logic — exact relations (brief corrected)

All relations below are pure `IsLittleO.add/sub` plus the pointwise
identity $D=S+T$ (§1.2, compiled). **No `Main→∞` hypothesis is needed**
for any of them (contrast Phase 30, where the fixed-$Y$ small part is
free *because* it is bounded and $\mathrm{Main}\to\infty$; the moving
small part is not bounded — card_small $\asymp X/\log X$ — so no free
part exists here). In scratch I compiled:
`HTADFour_of_small_top` ($B\land T\!p\Rightarrow A$, via `.add` +
`funext`), `top_of_HTAD_small` ($A\land B\Rightarrow T\!p$, via `.sub`),
`small_of_HTAD_top` ($A\land T\!p\Rightarrow B$, via `.sub`) — all exit 0,
standard axioms.

### 3.1 The implication graph

Provable from identity alone:
- $B\land T\!p\Rightarrow A$;  $A\land B\Rightarrow T\!p$;
  $A\land T\!p\Rightarrow B$. Hence
  $(B\land T\!p)\iff(A\land B)\iff(A\land T\!p)$.
- $\mathrm{CSH}\Rightarrow B$ (§1.3). Hence $\mathrm{CSH}\land T\!p\Rightarrow A$
  (`HTADFour_of_top_small` shape ✓), and $\mathrm{CSH}\land A\Rightarrow T\!p$.
- Under assumption $B$ (in particular under CSH): $T\!p\iff A$.
  Under assumption $T\!p$ conversely: $B\iff A$.

**Not provable** (abstract sequence countermodels with
$\mathrm{Main}(X)=X$, using the compiled scratch fact
`not_isLittleO_cast_id`: $(X\mapsto X)\ne o(X\mapsto X)$; $D:=S+T$):
- **CM1** $S=\mathrm{Main},\ T=-\mathrm{Main}$: $A$ holds ($D=0$), $B$ and
  $T\!p$ fail. ⟹ $A\nRightarrow B$, $A\nRightarrow T\!p$, and
  $A\iff(B\land T\!p)$ is **false** (only $\Leftarrow$ holds). *This
  corrects the brief's stated equivalence.*
- **CM2** $S=\mathrm{Main},\ T=0$: $T\!p$ holds, $A$ and $B$ fail.
  ⟹ $T\!p\nRightarrow A$ (TopBlockHyp alone is insufficient — the brief
  is right that it "needs small too", i.e. needs $B$, not merely $A$).
- **CM3** $S=0,\ T=\mathrm{Main}$: $B$ holds, $A$ and $T\!p$ fail. ⟹ $B\nRightarrow A$.
- **CM4** $S=0,\ T=\mathrm{Main},\ C\equiv0$: CSH holds and
  $\lVert S\rVert^2\le C$ holds, $A$ fails. ⟹ CSH alone $\nRightarrow A$
  (both inputs in `HTADFour_of_top_small` are essential).
- **CM5** $S=0,\ C=\mathrm{Main}^2$: $\lVert S\rVert^2\le C$ and $B$ hold,
  CSH fails. ⟹ $B\nRightarrow\mathrm{CSH}$: sqrt transfer is one-way;
  CSH is strictly stronger than the $B$ it is used to prove.

Answers to the brief's questions: **TopBlockHyp is not implied by
HT-AD** (CM1). $T\!p\iff A$ holds only jointly with $B$:
$(A\land B)\iff(B\land T\!p)$; $T\!p$ alone is strictly weaker than
$A\land B$ (CM2). Since CSH $\Rightarrow B$, under CSH one does get
$T\!p\iff A$ — but CSH is heuristically false (§2), so this collapse is
practically vacuous: with both CSH dead and $A$ the goal, $T\!p$ and
$B$ are a priori *two* HT-AD-strength statements (each equivalent to
$A$ given the other), not one.

### 3.2 Content of TopBlockHyp

$T\!p$ is the genuine remainder: top primes have $p>X/4$ and
$d_p>X/4$. **Truncation warning:** in Phase 31 truncated data the top
block's $\mathrm{Main}_Q$ share is only $0.2$–$0.9\%$ at the corner —
an artefact of $\omega^Q$ missing the $q>Q$ tail (true $\omega_p$ is
larger by $\asymp\log p$ per term, and large-$d_p$ blocks lose the most).
With true $\omega_p$, the top block carries a $\Theta(1)$ share of
Main heuristically, so $T\!p$ asserts real cancellation
$\nu_{\mathrm{top}}-\mathrm{Main}_{\mathrm{top}}=o(\mathrm{Main})$ with
both sides $\Theta(\mathrm{Main})$ — it is *not* a small-remainder
triviality, and the same CS estimate applied to the top block would
overshoot by the same $\mathrm{card}_{\mathrm{top}}$ factor. Per
Phase 29 S1, the top regime is the $e_q>X$ singleton-fibre regime
(dual modulus exceeds dual length; no $q$-side averaging mechanism),
which is the documented blocker for any direct proof. $T\!p$ should be
labelled exactly that: HT-AD-strength, singleton-regime, open.

---

## 4. Recommended exact Lean statements + snapshot status

### 4.1 Definitions/hypotheses (names as briefed; match `Phase32TopBlock.lean`)

```lean
noncomputable def smallMovingSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ordFour p ≤ X / 4),
    ((nuFour k p : ℝ) - mainTermFour k p)

noncomputable def topMovingSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4),
    ((nuFour k p : ℝ) - mainTermFour k p)

noncomputable def PairsSumSmallFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ordFour p ≤ X / 4),
    (pairsCardFour k p : ℝ)

theorem small_add_topMovingFour (k : ℤ) (X : ℕ) :
    smallMovingSumFour k X + topMovingSumFour k X =
      nuSumFour k X - mainFour k X   -- Finset.sum_filter_add_sum_filter_not, funext form in use

theorem smallMovingSumFour_sq_le (k : ℤ) (X : ℕ) :
    ‖smallMovingSumFour k X‖ ^ 2 ≤
      (((admLeFour k X).filter (fun p => ordFour p ≤ X / 4)).card : ℝ) *
        PairsSumSmallFour k X        -- §1.2, compiled

/-- CS-route hypothesis — HEURISTICALLY FALSE (Phase 32 S3: overshoot
≳ X/log X over Main²; see PHASE32_SPLIT_REDTEAM.md §2). Retained only as
the exact requirement of the Cauchy–Schwarz route. -/
def SmallMovingBoundHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun X => (((admLeFour k X).filter (fun p => ordFour p ≤ X / 4)).card : ℝ) *
      PairsSumSmallFour k X)
    (fun X => (mainFour k X) ^ 2)

/-- Top-block hypothesis: top-moving defect is o(Main). HT-AD-strength
given small=o(Main); singleton-fibre (e_q > X) regime — see §3. -/
def TopBlockHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (topMovingSumFour k) (mainFour k)

theorem HTADFour_of_top_small {k : ℤ}
    (htop : TopBlockHypFour k) (hsmall : SmallMovingBoundHypFour k) :
    HTADFour k
```

(Base-2 `Two` analogues with `admLeTwo`/`ordTwo`/`pairsCardTwo`/
`defectSqTwo_term_le`, mutatis mutandis.) **Add** the two converse
implications (compiled in scratch, §3) so the file states the logic
honestly and does not invite the false $A\iff(B\land T\!p)$ reading:

```lean
theorem topBlockHypFour_of_HTAD_of_small {k : ℤ} (h : HTADFour k)
    (hsmall : Asymptotics.IsLittleO Filter.atTop (smallMovingSumFour k) (mainFour k)) :
    TopBlockHypFour k
theorem smallMovingFour_isLittleO_of_HTAD_top {k : ℤ} (h : HTADFour k)
    (htop : TopBlockHypFour k) :
    Asymptotics.IsLittleO Filter.atTop (smallMovingSumFour k) (mainFour k)
```

Proofs: `h.sub hsmall` / `h.sub htop` plus
`topMovingSumFour k = (fun X => nuSumFour k X - mainFour k X) - smallMovingSumFour k`
by `funext` + `linarith [small_add_topMovingFour k X]` (Phase 30 pattern,
`Phase30Split.lean:207-214`; scratch-compiled).

### 4.2 Snapshot audit of `ProofGen/Erdos479/Phase32TopBlock.lean`

Present during this audit as an **untracked** file (not yet imported by
`ProofGen.lean`, whose Erdős-479 block ends at `Phase31Dyadic` +
`Main`; the lead must add the import before `lake build` will check it).
It was edited concurrently (10352 B at 01:18 → 10614 B at 01:21 →
11486 B at 01:22). **Final audited snapshot (01:22, 11486 B):**
`lake env lean ProofGen\Erdos479\Phase32TopBlock.lean` exits **0**, no
errors — the file's statements match §4.1 and all its theorems
(identity, CS bounds, sqrt transfers, `HTAD*_of_top_small`) compile
standalone. (This is *not* a `lake build` claim: the file is not yet in
the barrel, and no full build was run per brief.)

For the record, intermediate snapshots (01:19–01:21) failed with exit 1
confined to the two sqrt-transfer theorems, on exactly these pitfalls,
worth keeping as warnings against future edits:

- `h.bound` after `rw [Asymptotics.isLittleO_iff] at h` — `h` is then a
  $\forall_{\!c}$-function, `.bound` does not apply (keep `h` as
  `IsLittleO` and use `h.bound`, rewriting only the goal);
- `le_trans hX` with `hX : ‖C X‖ ≤ c²‖Main²‖` where `C X ≤ ?` is needed —
  strip $\lVert C\rVert$ via $C\ge0$ (`Real.norm_of_nonneg`, as the fixed
  proof now does at ll.154-161) and $\lVert\mathrm{Main}^2\rVert=
  \mathrm{Main}^2$ via `sq_nonneg`/`abs_of_nonneg`;
- final `rw […] at hle ⊢` failing on `hle` (RHS already
  `c * mainFour k X`, no `|mainFour k X|` pattern) — the fixed proof
  uses `simp only […] at hle ⊢` (l.165).

Statement-level audit of the final snapshot: names match §4.1;
`SmallMovingBoundHypFour` docstring (l.121-122) correctly flags
heuristic falsity; `TopBlockHypFour` docstring (ll.22-23, 200) correctly
flags the singleton-fibre regime. **No statement changes requested.**

### 4.3 Optional simplification: generic sqrt lemma instead of duplicated inline proofs

Insert §1.3's `isLittleO_of_sq_le` (generic, compiled) and prove both
corollaries as:

```lean
theorem smallMovingSumFour_isLittleO_of_bound {k : ℤ}
    (h : SmallMovingBoundHypFour k) :
    Asymptotics.IsLittleO Filter.atTop (smallMovingSumFour k) (mainFour k) := by
  apply isLittleO_of_sq_le (g := mainFour k)
    (C := fun X => (((admLeFour k X).filter (fun p => ordFour p ≤ X / 4)).card : ℝ) *
      PairsSumSmallFour k X)
  · intro X; exact mainFour_nonneg
  · filter_upwards with X
    refine mul_nonneg (by positivity) ?_
    unfold PairsSumSmallFour
    exact Finset.sum_nonneg (fun p _ => by positivity)
  · filter_upwards with X
    exact smallMovingSumFour_sq_le k X
  · exact h
```

(scratch-compiled, exit 0, standard axioms; base-2 identical with
`mainTwo_nonneg`). Do **not** `rw [Asymptotics.isLittleO_iff] at h`
before using `h.bound` — after that rewrite `h` is a
$\forall_{\!c}$-function and `.bound` fails (the earlier snapshot's
first error).

---

## 5. Residual risks / what is NOT established

1. **Heuristic inputs in §2 are unproved** (and mostly unprovable with
   current machinery): positive density of $P_k$ / order distribution
   giving card_small $\asymp X/\log X$; $\omega_p$ averages;
   $\mathrm{Main}=O(\mathrm{polylog})$ upper heuristic. The
   *lower* bound $C\ge C_{\mathrm{lb}}$ from data is rigorous arithmetic
   on truncated quantities; its conversion to falsity of CSH needs
   (C3). Verdict stands as heuristic with $\ge10^4$ margin at $10^6$.
2. **`pairs_p ≥ ω_p` is not formalized** in-repo. Not needed for the
   definitions/implications of §4.1; only needed if the lead wants a
   formal *lower* bound companion to CSH (recommended label instead:
   keep the docstring warning, §4.1).
3. **$B$ ($S=o(\mathrm{Main})$) has no viable proof route in this
   package** — CSH is dead (§2), and $B$ is HT-AD-strength given $T\!p$.
   Any Phase 32 claim of progress must supply a non-CS mechanism for
   $B$ or for $T\!p$; the split alone restructures HT-AD into two
   blocks, exactly as Phase 30's fixed-$Y$ split did (S3 audit there:
   "vacuous restructuring" for fixed $Y$; here worse — not even one
   side is free).
4. **Snapshot churn:** `Phase32TopBlock.lean` changed during the audit;
   §4.2 describes the final 01:22 snapshot (standalone compile exit 0).
   Full `lake build` sign-off still requires the barrel import in
   `ProofGen.lean` and a build run after it — this report makes no
   `lake build` claim.

## Files / reproducibility

- Scratch (exit 0, standard axioms): `phase32_s3_scratch.lean`,
  `phase32_s3_probe.lean` in `C:\Users\davea\AppData\Local\Temp\opencode\`
  (`cs_real`, `isLittleO_of_sq_le`, `small_add_topMovingFour`,
  `smallMovingSumFour_sq_le`, `smallMovingSumFour_isLittleO_of_bound`,
  `HTADFour_of_small_top`, `top_of_HTAD_small`, `small_of_HTAD_top`,
  `not_isLittleO_cast_id`).
- Data: `research/phase31/computational/phase31_dyadic.json`
  (blocks bracket $Y=X/4$ inside $j=17$ at $X=10^6$; recomputed tables
  in §2 from `grid_X_by_Q_with_blocks`, diagonal $Q=\min(10X,10^7)$).
- Repo files read (not edited): `Phase31Dyadic.lean`, `Phase30Split.lean`,
  `Phase26LSQ.lean`, `Phase23HTAD.lean`, `Phase15HDBridge.lean`,
  `Phase20AbcBridge.lean`, snapshot of `Phase32TopBlock.lean`.
- This report: `research/phase32/PHASE32_SPLIT_REDTEAM.md`.
