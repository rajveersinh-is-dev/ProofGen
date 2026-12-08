# Phase 44 — Dedekind-Zeta Infrastructure Audit (S1)

**Scope.** Exact inventory of z-adic analytic infrastructure in Mathlib v4.36.0
(`lean-toolchain`: `leanprover/lean4:v4.36.0`) relevant to proving, for a **fixed**
number field $K_{m,n}=\mathbb Q(\zeta_{2\ell},4^{1/2m},k^{1/2n})$, the prime ideal
theorem $\psi_K(x)\sim x$ via Dedekind zeta + Wiener–Ikehara, and then isolating
completely split primes (density $c_{m,n}=1/[K_{m,n}:\mathbb Q]$) as required by
`SectorSplitHypFour` (`ProofGen/Erdos479/Phase43Split.lean:368-376`).

**Method.** Direct reads + `grep` over `.lake/packages/mathlib/Mathlib` (v4.36.0).
Paths below are relative to `Mathlib/` unless stated. No Lean files were edited.
Negative statements ("no X in Mathlib") are backed by the grep patterns logged in
the Appendix.

**Downstream target (recap, verified in source).** `SectorSplitHypFour` requires
*natural* density with $o(\pi(X))$ error, uniform on finite ranges of levels:
`|(levelCountFour k X m n) - c_{m,n} * π(X)| ≤ ε * π(X)` for `m,n ≤ M`
(`Phase43Split.lean:370-372`). Dirichlet density alone does **not** discharge this
(see §5.3).

---

## 0. Executive verdict

> **BLOCKED at (ii) (continuation), with (i) (Euler product) as an independent
> missing construction. The $\psi_K$ route is not feasible in ≤2–3 phases.**
> Items (iii) and (iv) are constructible *given* (i)+(ii) (~1 phase each,
> following existing Mathlib templates over $\mathbb Q$), and (v) is
> small–medium given $\psi_K$ — including split-prime isolation, which needs
> **no** character twists (§4(v)). The critical path is (ii): Mathlib's ideal
> counting is main-term-only ($\sim \kappa x$, no power-saving error term
> anywhere), and every alternative continuation route (theta/Poisson functional
> equation; abelian factorisation into Dirichlet $L$-functions over $\mathbb Q$;
> relative Hecke theory over $\mathbb Q(\zeta_{2\ell})$) is also missing its
> analytic core in Mathlib. Sequencing recommendation in §6.

---

## 1. `NumberTheory/NumberField/DedekindZeta.lean` (93 lines, verified)

Complete inventory — the file contains exactly:

| Item | Location | Content |
|---|---|---|
| `NumberField.dedekindZeta` | `:50-51` | `LSeries (fun n ↦ Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s` — Dirichlet series of ideal counts $a_n=\#\{I:NI=n\}$, as a function $\mathbb C\to\mathbb C$ (junk outside convergence) |
| `dedekindZeta_residue` | `:57-59` | $\kappa_K=\dfrac{2^{r_1}(2\pi)^{r_2}\,\mathrm{Reg}(K)\,h_K}{w_K\sqrt{|\mathrm{disc}\,K|}}$ |
| `dedekindZeta_residue_pos`, `_ne_zero` | `:66-73` | positivity of $\kappa_K$ |
| `tendsto_sub_one_mul_dedekindZeta_nhdsGT` | `:78-79` | **Dirichlet class number formula**, real axis only: `Tendsto (fun s : ℝ ↦ (s-1) * dedekindZeta K s) (𝓝[>] 1) (𝓝 κ_K)` |

Proof mechanism (`:80-91`): the generic Abelian residue lemma
`LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg`
(`NumberTheory/LSeries/SumCoeff.lean:364`) fed with the counting asymptotic
`Ideal.tendsto_norm_le_div_atTop₀` (`NumberField/Ideal/Asymptotics.lean:127`).

**Confirmed absences** (grep `dedekindZeta` over all of Mathlib: 13 matches,
*all* inside this one file):

- **No Euler product.** No `tprod`/`HasProd` over prime ideals or rational
  primes; multiplicativity of $a_n$ is never stated.
- **No complex continuation.** No `Differentiable`, `Analytic`, `ContinuousOn`,
  or meromorphic-extension statement for `dedekindZeta`. The only limit theorem
  is along $\mathcal N[>]1$ **in $\mathbb R$** (`:79`), i.e. the Abelian
  (real-axis) residue — strictly weaker than boundary behaviour on $\Re s=1$.
- **No nonvanishing.** Nothing about zeros of $\zeta_K$ anywhere.
- No logarithm, no logarithmic derivative, no von Mangoldt function over ideals.

Available cheap consequence (not in the file, one lemma away): $A(x)=\sum_{n\le x}a_n\sim\kappa x$ implies $A(x)=O(x)$, hence
`LSeriesSummable (a_·) s` for $\Re s>1$ by
`LSeriesSummable_of_sum_norm_bigO_and_nonneg` (`NumberTheory/LSeries/SumCoeff.lean:90-94`).
So the *convergence half-plane* $\Re s>1$ for $\zeta_K$ is available today;
nothing on or beyond $\Re s=1$ is.

## 2. `NumberTheory/NumberField/Ideal/Asymptotics.lean` (162 lines) — counting results

Exactly three theorems, all pure main-term asymptotics ($A(x)/x\to\kappa$, no
rate). $\kappa$ denotes $\dfrac{2^{r_1}(2\pi)^{r_2}\mathrm{Reg}(K)h_K}{w_K\sqrt{|\mathrm{disc}\,K|}}$.

1. **Per ideal class** (`:79-84`):
   `Ideal.tendsto_norm_le_and_mk_eq_div_atTop (C : ClassGroup (𝓞 K))`:
   $\#\{I\ne0: NI\le s,\ [I]=C\}\,/s \to \kappa/h_K$ (constant
   $\tfrac{2^{r_1}(2\pi)^{r_2}\mathrm{Reg}}{w\sqrt{|\mathrm{disc}|}}$).
2. **All nonzero ideals** (`:127-131`),
   `Ideal.tendsto_norm_le_div_atTop₀`:
   $\#\{I\in(\mathrm{Ideal}\,\mathcal O_K)^0: NI\le s\}/s\to\kappa$.
3. **All ideals** (`:151-154`), `Ideal.tendsto_norm_le_div_atTop`:
   $\#\{I: NI\le s\}/s\to\kappa$ (differs by the unit ideal; proved from (2)
   via `card_norm_le_eq_card_norm_le_add_one`, `:160`).

**Error terms: none exist.** Grep for `isBigO|IsBigO|isLittleO` in this file:
**0 matches**. No $O(x^\theta)$ bound, no $o(x)$ rate, no second term — in this
file or (grep `tendsto_norm_le` over Mathlib) anywhere else. The proof route is
qualitative lattice counting: `ZLattice.covolume.tendsto_card_le_div'`
(`Algebra/Module/ZLattice/Covolume.lean:373-380`), whose statement is only
`Nat.card ({x∈X | F x ≤ c} ∩ L)/c → volume/covolume` — a squeeze/density
statement with no quantitative error (its private engine
`tendsto_card_le_div''_aux`, `Covolume.lean:249`, likewise has no rate).
`Asymptotics.lean:122` uses only that the frontier of the norm-one region
`normLeOne K` has measure zero (`volume_frontier_normLeOne`); no Lipschitz /
shell-volume estimate is available or proved.

Consequence used downstream: (2) gives $A(x)=O(x)$ (hence $\Re s>1$ convergence,
§1) and the real-axis residue, but **cannot** give continuation to $\Re s\ge1$:
the partial-summation integral (§3.2) needs $A(t)-\kappa t=O(t^\theta)$,
$\theta<1$, to converge on the line.

## 3. $L$-series analytic infrastructure (over $\mathbb Q$ — all reusable templates)

### 3.1 Wiener–Ikehara (exists, complete)

`NumberTheory/LSeries/WienerIkehara.lean` (714 lines). Main results
(`:33-36`): `WienerIkehara.tendsto_sum_div`, `tendsto_sum_range_div`, and
smoothed variants. Exact hypotheses (`:105-107`):

```lean
variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ}
  (bound : ∀ n, ∑ i ∈ .range n, f i ≤ C * n)
  (hG : ContinuousOn G {s | 1 ≤ s.re})
  (hG' : EqOn G (fun s ↦ LSeries ↗f s - A / (s - 1)) {s | 1 < s.re})
  (hpos : 0 ≤ f)
```

Conclusions: `tendsto_sum_range_div` (`:693`)
`Tendsto (fun N ↦ (∑ i ∈ .range N, f i) / N) atTop (𝓝 A)` and
`tendsto_sum_div` (`:700`) for real $x$. Reference application (the template
for §4(iv)): `WeakPNT.lean:62-69`, where PNT in APs is deduced from
`WienerIkehara.tendsto_sum_div` with
`G := ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a`.
**No Newman-type analytic theorem exists in Mathlib** (grep `Newman` in
`NumberTheory/LSeries`: no matches); Wiener–Ikehara with the hypotheses above
is the only Tauberian package.

### 3.2 Partial summation / integral representation (exists — the continuation machine)

`NumberTheory/LSeries/SumCoeff.lean`:

- `LSeriesSummable_of_sum_norm_bigO` (`:77-80`): partial sums $\sum_{k\le n}\|f_k\|=O(n^r)$ $\Rightarrow$ `LSeriesSummable f s` for $r<\Re s$; real nonneg version `LSeriesSummable_of_sum_norm_bigO_and_nonneg` (`:90-94`).
- `LSeries_eq_mul_integral` (`:137-140`) and `_of_nonneg` (`:161-165`):
  $\mathrm{LSeries}\,f\,s = s\int_1^\infty A(t)\,t^{-(s+1)}\,dt$ where
  $A(t)=\sum_{k\le\lfloor t\rfloor}f_k$, valid for $r<\Re s$ under $A(t)=O(t^r)$.

This is precisely the tool that turns $A(t)=\kappa t+O(t^\theta)$ into
continuation: write $\zeta_K(s)=\frac{\kappa s}{s-1}+s\int_1^\infty E(t)t^{-(s+1)}dt$
with $E(t)=O(t^\theta)$; the integral is holomorphic for $\Re s>\theta$.
With only $A(t)\sim\kappa t$ (Mathlib's current state) it yields nothing beyond
$\Re s>1$.

- Real-axis residue (Abelian): `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg` (`SumCoeff.lean:364-367`) — this is all that `DedekindZeta.lean:79` uses.

### 3.3 Logarithmic derivative on $\Re s>1$ (exists over $\mathbb Q$)

- `LSeries_deriv` (`NumberTheory/LSeries/Deriv.lean:87`): termwise
  differentiation of an $L$-series below its abscissa.
- $\mathbb Q$-identities: `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`
  (`NumberTheory/LSeries/Dirichlet.lean:439-440`) and the Dirichlet-twist version
  `LSeries_twist_vonMangoldt_eq` (`Dirichlet.lean:412-413`), proved via
  $\Lambda\ast\zeta=\log$ and `LSeries_convolution'`.
- Euler-product log form: `DirichletCharacter.eulerProduct_log_eq_LSeries`
  (`NumberTheory/EulerProduct/DirichletLSeries.lean:221-222`),
  `LSeries_eq_exp_LSeries` (`:260-261`), `riemannZeta_eulerProduct` (`:104`).

### 3.4 Continuation of Dirichlet $L$ over $\mathbb Q$ (exists)

`NumberTheory/LSeries/DirichletContinuation.lean`: `DirichletCharacter.LFunction`
(`:60`), agreement with the series for $\Re s>1` (`:74`),
`differentiableAt_LFunction` (`:91`), and the pole-removal package for the
trivial character: `LFunctionTrivChar₁` (`:345-347`, the
`Function.update (fun s ↦ (s-1)*L s) 1 c` trick),
`continuousOn_neg_logDeriv_LFunctionTrivChar₁` (`:376-378`) and
`continuousOn_neg_logDeriv_LFunction_of_nontriv` (`:396-400`). This is the exact
template for assembling the Wiener–Ikehara auxiliary $G$ for $\zeta_K$
(compare `vonMangoldt.continuousOn_LFunctionResidueClassAux`, used in
`WeakPNT.lean:67`).

### 3.5 Nonvanishing over $\mathbb Q$ (exists; 3-4-1 core is reusable)

`NumberTheory/LSeries/Nonvanishing.lean` (493 lines):

- Key positivity lemma `re_log_comb_nonneg'` (`:227-228`): for $0\le a<1$, $|z|=1$,
  $3\Re(-\log(1-a))+4\Re(-\log(1-az))+\Re(-\log(1-az^2))\ge0$. **Pure complex
  analysis — reusable verbatim for $\zeta_K$** with $a=N\mathfrak p^{-\sigma}$,
  $z=N\mathfrak p^{-it}$.
- `norm_LSeries_product_ge_one` (`:291-293`): $|L(\mathbf 1,1+x)^3L(\chi,1+x+iy)^4L(\chi^2,1+x+2iy)|\ge1$ via Euler factors.
- Main: `DirichletCharacter.LFunction_ne_zero_of_one_le_re` (`:404-407`),
  `LFunction_apply_one_ne_zero` (`:412-413`),
  `riemannZeta_ne_zero_of_one_le_re` (`:417-421`).
- The quadratic-character-at-$s=1$ special case (`:206-217`, private
  `zetaMul` positivity argument) is needed over $\mathbb Q$ because
  $L(\chi^2,1)$ must be handled; for $\zeta_K$ the pole at $1$ is already known
  (residue $\kappa_K>0$), so this case evaporates — see §4(iii).

### 3.6 `ZetaZeros.lean` (78 lines) — what it is and is not

`NumberTheory/LSeries/ZetaZeros.lean` proves only that the zeros of
`riemannZeta` are discrete/closed
(`isClosed_riemannZetaZeros :61`, `isDiscrete_riemannZetaZeros :64`,
`IsCompact.inter_riemannZetaZeros_finite :68`), using analyticity plus
`riemannZeta_ne_zero_of_one_le_re` (`:46`). **No zero-free region** of
de la Vallée Poussin type ($1-c/\log|t|$) is proved or needed: Wiener–Ikehara
requires only $\Re s\ge1$ behaviour, and Mathlib has no stronger zero-free
technology to borrow for $\zeta_K$ either.

### 3.7 PNT / PNT in APs over $\mathbb Q$ (exists)

`NumberTheory/LSeries/WeakPNT.lean`: von Mangoldt PNT in APs
`ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop` (`:74-76`),
`Chebyshev.tendsto_psi_div_atTop` (`:84`), `Nat.isEquivalent_primeCounting`
(`:143-144`), `Nat.isEquivalent_card_prime_modEq` (`:166-168`). Chebyshev
bounds: `Chebyshev.theta_le_log4_mul_x` (`NumberTheory/Chebyshev.lean:190`),
`Chebyshev.sum_range_vonMangoldt_le` ($\sum_{i<N}\Lambda i\le(\log4+4)N$, `:500`),
`isLittleO_sum_vonMangoldt_with_sum_prime_log_with` (`:664`, the
$\psi\!\to\!\theta$ / prime-counting transfer template).

## 4. Roadmap for fixed $K=K_{m,n}$: itemised, costed

Notation: $d=[K:\mathbb Q]$, $\kappa=\mathrm{Res}_{s=1}\zeta_K>0$
(`DedekindZeta.lean:57-73`), $a_n=\#\{I:NI=n\}$,
$\Lambda_K(n)=\sum_{N\mathfrak p^k=n}\log N\mathfrak p$ (to be defined, (iv)),
$\psi_K(x)=\sum_{n\le x}\Lambda_K(n)$.

**Available today (cheap ingredients, verified):** convergence of $\zeta_K$ for
$\Re s>1$ (§1, via `SumCoeff.lean:90`); ideal UFD instance
`Ideal.uniqueFactorizationMonoid` (`RingTheory/DedekindDomain/Ideal/Basic.lean:433`);
multiplicativity of the norm as a monoid hom, `map_mul Ideal.absNorm`
(`RingTheory/Ideal/Norm/AbsNorm.lean:36,264`); finiteness of norm fibres
`Ring.HasFiniteQuotients.finite_absNorm_eq` (`AbsNorm.lean:311`) and over
`HeightOneSpectrum` (`AbsNorm.lean:321`); fundamental identity for Galois
extensions `#primesOver·e·f=|G|` (`NumberTheory/RamificationInertia/Galois.lean:221-222`,
and $\sum_{\mathfrak p\mid p}e_{\mathfrak p}f_{\mathfrak p}=d$ in general).

### (i) Euler product $\zeta_K(s)=\prod_{\mathfrak p}(1-N\mathfrak p^{-s})^{-1}$, $\Re s>1$

**Status: MISSING in Mathlib.** No statement exists (grep `dedekindZeta`, §1).
*Route A (over $\mathbb Q$-primes):* prove $(a_n)$ multiplicative —
$a_{mn}=a_ma_n$ for $\gcd(m,n)=1$ via unique factorisation of ideals
(`Ideal.uniqueFactorizationMonoid`, `Basic.lean:433`) and `map_mul absNorm` —
plus the local identity $\sum_k a_{p^k}X^k=\prod_{\mathfrak p\mid p}(1-X^{f_{\mathfrak p}})^{-1}$,
then apply the generic `ArithmeticFunction.IsMultiplicative.eulerProduct_tprod`
(`NumberTheory/EulerProduct/Basic.lean:261-264`) at $X=p^{-s}$ (summability from
§1). *Route B (over prime ideals):* `tprod` over
`HeightOneSpectrum (𝓞 K)` (≅ nonzero prime ideals,
`NumberField/DirichletDensity.lean:16-17,50`), grouped by norm via absolute
convergence for $\Re s>1$; gives the log form directly.
**Effort: medium–large construction, ≥2 phases** (new file(s): multiplicativity
of ideal counts + local factor combinatorics + convergence bookkeeping).
No Mathlib lemma shortens this; it is self-contained and reusable for any $K$.

### (ii) Continuation to $\Re s\ge1$ (meromorphic, simple pole at 1)

**Status: BLOCKED — this is the load-bearing gap.** Mathlib has no
$O(x^\theta)$ ideal-count error (§2) and no continuation theorem for
`dedekindZeta`. Options:

- **(ii-a) Quantitative lattice error term.** Strengthen
  `ZLattice.covolume.tendsto_card_le_div'` (`Covolume.lean:373`) to
  $A(x)=\kappa x+O(x^\theta)$, $\theta<1$ (any $\theta<1$ suffices, via
  `LSeries_eq_mul_integral`, `SumCoeff.lean:137`), for the fundamental-cone
  region in the mixed embedding. Requires boundary-shell lattice estimates for
  `normLeOne K` — Mathlib proves only `volume (frontier …)=0`
  (`Asymptotics.lean:120-122`); no Lipschitz/shell bound exists. **Effort:
  major multi-phase analytic-geometry project; genuine risk.**
- **(ii-b) Theta/Poisson functional equation** for partial zetas
  $\zeta_{K,C}(s)$ (per ideal class — the decomposition already present in
  `Asymptotics.lean:79`). Mathlib has Poisson summation
  (`Analysis/Fourier/PoissonSummation.lean` exists) but no theta–Mellin
  package for ideal lattices, no archimedean factors for the mixed embedding,
  no partial-zeta continuation. **Effort: research-scale, many phases** (this
  is essentially Siegel's proof of the functional equation).
- **(ii-c) Abelian factorisation over $\mathbb Q$** (§5.4): blocked by missing
  Kronecker–Weber/conductor theory and missing Hecke analytics.

No ≤2–3 phase path to (ii) exists in current Mathlib. Note $\theta<1$ error
term(s) would simultaneously give differentiability of the continued
$\zeta_K$ on $\Re s>\theta\setminus\{1\}$, needed in (iii)/(iv).

### (iii) Nonvanishing on $\Re s=1$, $s\ne1$

**Status: MISSING, but constructible given (i)+(ii) (~1 phase).** Adaptation of
`Nonvanishing.lean`: per-prime-ideal 3-4-1 inequality from the reusable
`re_log_comb_nonneg'` (`:227`) with $a=N\mathfrak p^{-\sigma}$, $z=N\mathfrak p^{-it}$;
new work is the $\zeta_K$ analogue of `norm_LSeries_product_ge_one` (`:291`)
(needs $\sum_{\mathfrak p}N\mathfrak p^{-\sigma}<\infty$ for $\sigma>1$, from (i))
and the `IsBigO` contradiction of `LFunction_ne_zero_of_not_quadratic_or_ne_one`
(`:359-387`), using $\zeta_K(\sigma)=O(1/(\sigma-1))$ as $\sigma\downarrow1$
(real-axis residue, `DedekindZeta.lean:79`) and differentiability from (ii).
**Correction to the brief's parenthetical:** the third factor must be
$\zeta_K(\sigma+2it)$ (per-Euler-factor inequality over prime ideals of $K$);
rational $\zeta(2s)$ (`riemannZeta_ne_zero_of_one_le_re`, `Nonvanishing.lean:417`)
cannot be substituted — its Euler factors are over $\mathbb Q$-primes with
$a=p^{-\sigma}$, not $N\mathfrak p^{-\sigma}$.

### (iv) $\Lambda_K$, logarithmic derivative, Wiener–Ikehara hypotheses

**Status: definitions/lemmas MISSING (grep `vonMangoldt` in
`NumberTheory/NumberField`: 0 matches; only
`ArithmeticFunction.vonMangoldt` over $\mathbb Z$-prime-powers,
`NumberTheory/ArithmeticFunction/VonMangoldt.lean:65`), constructible given
(i) (~1 phase), with (ii)+(iii) for the boundary steps:**

- Define $\Lambda_K:\mathbb N\to\mathbb R$,
  $\Lambda_K(n)=\sum_{N\mathfrak p^k=n}\log N\mathfrak p$; nonnegativity trivial.
- Identity $\mathrm{LSeries}\,\Lambda_K\,s=-\zeta_K'(s)/\zeta_K(s)$ for
  $\Re s>1$: adapt `LSeries_twist_vonMangoldt_eq` (`Dirichlet.lean:412`) /
  `eulerProduct_log_eq_LSeries` (`EulerProduct/DirichletLSeries.lean:221`) to
  (i)'s log form $\log\zeta_K(s)=\sum_{\mathfrak p,k}\tfrac1k N\mathfrak p^{-ks}$,
  using `LSeries_deriv` (`Deriv.lean:87`). Also gives `LSeriesSummable` $\Re s>1$.
- **Chebyshev bound** `bound` in `WienerIkehara.lean:105`:
  $\Lambda_K(n)\le d\,\Lambda(n)$ pointwise (for $n=p^k$,
  $\Lambda_K(n)=\#\{\mathfrak p:N\mathfrak p=n\}\log p\le d\log p$ since
  $\#\{\mathfrak p\mid p\}\le\sum e_{\mathfrak p}f_{\mathfrak p}=d$), hence
  $\sum_{i<N}\Lambda_K(i)\le d(\log4+4)N$ by `Chebyshev.sum_range_vonMangoldt_le`
  (`Chebyshev.lean:500`). Small–medium.
- Assemble $G(s)=-\zeta_K'(s)/\zeta_K(s)-\tfrac1{s-1}$ (continued $\zeta_K$)
  with `EqOn` on $\Re s>1$ and `ContinuousOn` on $\Re s\ge1$: follow
  `PrimesInAP`'s `eqOn_/continuousOn_LFunctionResidueClassAux` +
  `DirichletContinuation.lean:345-400` pole-removal template; continuity at
  $s=1+it$ needs (iii), at $s=1$ the `Function.update` trick (`:346`).

### (v) Prime ideal theorem + split-prime isolation

**Given (i)–(iv), this step is small–medium — and isolation needs no character
twists.** $\psi_K(x)/x\to1$ is `WienerIkehara.tendsto_sum_div`
(`WienerIkehara.lean:700`) with $f=\Lambda_K$, $A=1$ (residue of
$-\zeta_K'/\zeta_K$ at the simple pole is $1$).
Split-prime isolation for **Galois** $K/\mathbb Q$ (our $K_{m,n}$ is Galois):
for unramified $p$ all $f_{\mathfrak p}$ equal a common $f_p$ and
$\#\{\mathfrak p\mid p\}\cdot f_p=d$ (`RamificationInertia/Galois.lean:221`), so
$\sum_{\mathfrak p\mid p}\log N\mathfrak p=d\log p$ for *every* unramified $p$.
Hence $\theta_K(x):=\sum_{N\mathfrak p\le x}\log N\mathfrak p
=d\!\!\sum_{\text{split }p\le x}\!\!\log p+O(\theta(\sqrt x))$ (non-split $p$
contribute only when $p^{f_p}\le x$, $f_p\ge2$, i.e. $p\le\sqrt x$; bound by
`Chebyshev.theta_le_log4_mul_x`, `Chebyshev.lean:190`), and
$\psi_K-\theta_K=\sum_{k\ge2}\sum_{N\mathfrak p^k\le x}\log N\mathfrak p
\le d\,\pi(\sqrt x)\log x=O(\sqrt x\log x)$ elementarily. Thus
$\sum_{\text{split }p\le x}\log p\sim x/d$, and
$\#\{p\le x:\text{split}\}\sim\pi(x)/d$ by the $\psi\to\pi$ transfer template
(`Chebyshev.lean:664`; cf. `WeakPNT.lean:108-116`). Fixed $K_{m,n}$ gives the
required uniformity over $(m,n)\le M$ for free (finite max of thresholds) —
matching the quantifier shape of `SectorSplitHypFour` (`Phase43Split.lean:370`).
Remaining algebraic input: $p$ splits completely in $K_{m,n}$ ⟺ the
`levelCountFour` conditions (`Phase43Split.lean:351-355`) for $p$ outside the
finite ramified set (Kummer/Phase 43 input; cyclotomic part §5.1).

## 5. Alternatives audited

### 5.1 Cyclotomic sub-result: EXISTS (small)

Splitting in $\mathbb Q(\zeta_m)$: for $p\nmid m$,
`inertiaDeg = orderOf (p : ZMod m)` and `ramificationIdx = 1`
(`NumberTheory/NumberField/Cyclotomic/Ideal.lean:293-294`, `:309-310`; general
form `inertiaDegIn_eq :397-398`). So $p$ splits completely ⟺ $p\equiv1\pmod m$,
and PNT in APs (`Nat.isEquivalent_card_prime_modEq`, `WeakPNT.lean:166-168`)
gives density $1/\varphi(m)=1/[\mathbb Q(\zeta_m):\mathbb Q]$ today.
**But** $K_{m,n}$ is Kummer *over* $\mathbb Q(\zeta_{2\ell})$: complete
splitting additionally requires the power-residue conditions
$4^{(p-1)/2m}=1$, $k^{(p-1)/2n}=1$ in `ZMod p` (`Phase43Split.lean:352-353`),
which are conditions modulo $p$, not congruences modulo a fixed integer.
PNT in APs is insufficient beyond the cyclotomic layer.

### 5.2 Relative PIT over $\mathbb Q(\zeta_{2\ell})$ via Hecke $L$-functions: BLOCKED (definitions only)

`NumberTheory/NumberField/HeckeLFunction.lean` (134 lines, Browning 2026)
contains **definitions only**: `HeckeCharacter R K := IdeleClassGroup R K →ₜ* ℂ`
(`:39`), `IsUnramifiedAt` (`:52-53`), `localPolynomial/localPowerSeries/localEulerFactor`
(`:111-121`), `LFunction` as `ArithmeticFunction.eulerProduct` over
`HeightOneSpectrum R` (`:125-126`), `LSeries` (`:129-130`). Grep
`HeckeCharacter` over all Mathlib: **only this file** (6 matches). There is no
continuation, no nonvanishing, no convergence/Euler-product theorem, no
relation to `dedekindZeta`, no finite-order ray-class characters, no relative
prime ideal theorem. Building (ii)+(iii) over the cyclotomic base is at least
as hard as over $\mathbb Q$ — it is not a shortcut. (The many other `Hecke`
hits in Mathlib are Hecke *rings/algebras* for modular forms and Hecke's bound
for cusp forms — unrelated.)

### 5.3 Dirichlet-density shortcut: INSUFFICIENT for the committed target

`NumberTheory/NumberField/DirichletDensity.lean` (147 lines) only *defines*
`HasDirichletDensity`/`dirichletDensity` (`:80-89`) and proves trivial bounds
($0\le\delta\le1$, `:115-145`); it computes no density. Even a proved
Dirichlet-density theorem for split primes (via (i) + real-axis
$L(\chi,1)\ne0$, `Nonvanishing.lean:412`) would give
$\lim_{s\downarrow1}\sum_{\text{split}}p^{-s}/\sum p^{-s}$, **not** the natural
density $\#\{\text{split}\le X\}\sim c\,\pi(X)$ with $o(\pi(X))$ error required
by `SectorSplitHypFour` (`Phase43Split.lean:370-372`). Substituting it would
weaken the target statement — not permitted; flagged here only to foreclose it.

### 5.4 Abelian factorisation $\zeta_K=\prod_\chi L(\chi,\cdot)$ over $\mathbb Q$: BLOCKED in Mathlib

Mathematically this bypasses (ii-a)/(ii-b) (continuation + nonvanishing would
be inherited from `DirichletContinuation`/`Nonvanishing`). But Mathlib has
**no Kronecker–Weber theorem** (grep: 0 matches), no conductor-existence API
for abelian extensions, and no Artin formalism. For the explicit fields
$K_{m,n}$, identifying Galois characters with Dirichlet characters requires
power-reciprocity laws in $\mathbb Q(\zeta_{2\ell})$; Mathlib contains only
*quadratic* reciprocity (`NumberTheory/LegendreSymbol/QuadraticReciprocity.lean:107`,
Jacobi form `JacobiSymbol.lean:423`) — no cubic/quartic/higher reciprocity.
Blocked for general $(m,n)$.

## 6. Verdict and recommended sequencing

**Verdict: BLOCKED at (ii); (i) independently missing. Not feasible in ≤2–3
phases.** Gap ledger (all citations Mathlib v4.36.0):

| # | Needed theorem | Status in Mathlib | Evidence |
|---|---|---|---|
| (i) | Euler product for $\zeta_K$, $\Re s>1$ | **missing** (constructible, ≥2 phases) | `dedekindZeta` only in `DedekindZeta.lean:50-79`; generic tool `EulerProduct/Basic.lean:261` |
| (ii) | Continuation to $\Re s\ge1$ | **missing — BLOCKER** (error term or theta f.e.; multi-phase research formalisation) | counting is $\sim$ only: `Ideal/Asymptotics.lean:127-154`, `ZLattice/Covolume.lean:373`; no `IsBigO` error (grep: 0) |
| (iii) | $\zeta_K\ne0$ on $\Re s=1$, $s\ne1$ | **missing, constructible given (i)+(ii)** (~1 phase) | template `LSeries/Nonvanishing.lean:227,291,404` |
| (iv) | $\Lambda_K$, log-derivative identity, WI hypotheses | **missing, constructible given (i)** (~1 phase) | no NumberField `vonMangoldt` (grep: 0); templates `LSeries/Dirichlet.lean:412`, `Chebyshev.lean:500`, `LSeries/DirichletContinuation.lean:345-400` |
| (v) | $\psi_K\sim x$; split density $1/d$ | **follows from (i)–(iv)** (small–medium; no twists needed) | `WienerIkehara.tendsto_sum_div` (`WienerIkehara.lean:700`); Galois weight argument §4(v) |
| §5.1 | Cyclotomic split density $1/\varphi(m)$ | **available today** (small) | `Cyclotomic/Ideal.lean:293` + `WeakPNT.lean:166` |
| §5.2 | Relative PIT over $\mathbb Q(\zeta_{2\ell})$ | **blocked** (Hecke = definitions only) | `NumberField/HeckeLFunction.lean:39-130`, no other uses |
| §5.4 | $\zeta_K=\prod L(\chi)$ over $\mathbb Q$ | **blocked** (no Kronecker–Weber / power reciprocity) | greps: 0; only quadratic reciprocity `LegendreSymbol/QuadraticReciprocity.lean:107` |

Wiener–Ikehara itself (§3.1), partial summation (§3.2), and the
$\mathbb Q$-side continuation/nonvanishing (§3.4–3.5) are **not** bottlenecks —
they are complete and directly reusable as templates. The entire deficit is
number-field-specific analysis built on top of `dedekindZeta`
(`DedekindZeta.lean`, 93 lines: definition + real-axis residue only).

**If the $\psi_K$ route is pursued**, recommended order: (1) do (i) first
(self-contained, any $K$, unblocks (iii)/(iv) modulo (ii)); (2) commit to
(ii-a) *or* (ii-b) explicitly as a multi-phase sub-project before promising
timelines — (ii-a) quantitative lattice counting is the more elementary but
still substantial path, (ii-b) theta/Poisson reuses `Analysis/Fourier/PoissonSummation.lean`
but needs the full partial-zeta Mellin package; (3) then (iii)+(iv) (~1–2
phases), then (v) (~1 phase). Do **not** route through Hecke-relative PIT
(§5.2) or a Dirichlet-density weakening (§5.3).

## Appendix — grep log (key patterns, `.lake/packages/mathlib/Mathlib`)

- `dedekindZeta` (all Mathlib): 13 matches, all in `NumberField/DedekindZeta.lean`.
- `WienerIkehara|Ikehara`: `NumberTheory/LSeries/WienerIkehara.lean` (+ applications in `WeakPNT.lean`, `PrimesInAP.lean`).
- `vonMangoldt` in `NumberTheory/NumberField`: 0 matches.
- `HeckeCharacter` (all Mathlib): 6 matches, all in `NumberField/HeckeLFunction.lean`.
- `KroneckerWeber`: 0 matches. `Newman` in `NumberTheory/LSeries`: 0 matches.
- `isBigO|IsBigO|isLittleO` in `NumberField/Ideal/Asymptotics.lean`: 0 matches.
- `eciprocity` in `NumberTheory`: only quadratic reciprocity
  (`LegendreSymbol/QuadraticReciprocity.lean`, `JacobiSymbol.lean`).
- `primeIdealTheorem|…psi…` naming search in `NumberTheory/NumberField`: no PIT statement.
- Files read in full: `NumberField/DedekindZeta.lean` (93 ll.),
  `NumberField/Ideal/Asymptotics.lean` (162 ll.),
  `NumberField/HeckeLFunction.lean` (134 ll.),
  `NumberField/DirichletDensity.lean` (147 ll.),
  `LSeries/ZetaZeros.lean` (78 ll.),
  `LSeries/Nonvanishing.lean` (493 ll.),
  `LSeries/SumCoeff.lean` (376 ll.),
  `LSeries/WienerIkehara.lean` (714 ll., headers + `:550-714` in detail).
