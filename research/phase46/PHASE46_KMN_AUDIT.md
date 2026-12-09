# Phase 46 — S1 (K_{m,n} Construction Auditor)

**Scope.** Audit only; no Lean files in the repository were edited. Scratch
checks were run in a temp file (Appendix A). Context: for the Phase 43/45
machinery (`splitCompletely` in `ProofGen/Erdos479/Phase45Isolation.lean:41-43`,
`levelCountFour` in `ProofGen/Erdos479/Phase41UB.lean:135-138`) we need, for
$K_{m,n}=\mathbb Q(\zeta_{2l},4^{1/2m},k^{1/2n})$, $l=\mathrm{lcm}(m,n)$:

- (i) a Lean construction with a `NumberField` instance;
- (ii) `IsGalois ℚ K_{m,n}`;
- (iii) `splitCompletely K_{m,n} p` ⟺ the `levelCountFour` conditions on $p$,
  up to finitely many exceptional primes;
- (iv) $\mathrm{finrank}_{\mathbb Q} K_{m,n} = \varphi(2l)\cdot l_{\mathrm{odd}}
  \cdot\gcd(m,n)_{\mathrm{odd}}\cdot d_2$ (Phase 43 S1, §3.5).

Standing hypotheses throughout this audit: $m,n\ge 1$, $k\in\mathbb Z\setminus\{0\}$,
$l=\mathrm{lcm}(m,n)\ge1$, $t=(p-1)/2$. For (iv) we further restrict to the
Phase 43 regime: $m,n$ **squarefree** and $k\in\{36,18,10,6,-30\}$ (the formula
as stated is only proved there; see §4.7).

## 0. Verdict

> **[Construction: route (a), the $\mathbb C$-adjoin, is recommended (exact
> definition in §1.1). Its `NumberField` instance, the explicit roots, the
> generic Galois criterion, the cyclotomic-subfield identification, and all
> tower instances needed downstream were verified in scratch (Appendix A,
> `lake env lean` exit 0). Splitting characterization (iii): feasible in
> ≤ 1 phase, with the finite exceptional set necessarily enlarged beyond
> $\{p\mid 2lk\cdot\mathrm{discr}\}$ to include conductor primes (§3.6) —
> this does not affect any density downstream. Degree closed form (iv):
> the tower $\varphi(2l)\cdot[K_{m,n}:F]$ is immediate, but the closed form
> is **not** in Mathlib and needs 1–2 further phases (§4, gaps G4–G8).]**

| Item | Status | New formalization needed |
|---|---|---|
| (i) Construction + `NumberField` | Route (a) scratch-verified | Assembly only (~50 lines) |
| (ii) `IsGalois ℚ K_{m,n}` | Criterion + generator-splitting scratch-verified | Assembly (~100 lines) |
| (iii) Split ⟺ level | Cyclotomic step in Mathlib; tower instances synth; $\mathbb Z/p$ power criterion proved in scratch | **Relative Kummer–Dedekind lemma (G1)**, conductor finiteness (G2), residue-field glue (G3) |
| (iv) `finrank` closed form | $\varphi(2l)$ in Mathlib (scratch-checked) | Single-generator order lemma (G4), two-generator Kummer pairing (G5), odd injectivity (G6), quadratic-subfield list (G7), arithmetic assembly (G8) |

The single most important correction to the brief's framing: **the
exceptional set in (iii) cannot be kept to $p\mid 2l\cdot\mathrm{discr}\cdot k$
for a Kummer–Dedekind proof** — primes dividing the conductor of
$\mathbb Z[\alpha]$ need not divide the field discriminant (example:
$\mathbb Q(\sqrt5)$, order $\mathbb Z[\sqrt5]$ has index $2$, conductor prime
above $2$, but $2\nmid\mathrm{discr}=5$). The characterization is
mathematically true for $p\nmid 2lk$ (Phase 43 Lemma 3.1), but formalizing
*that exact* range needs a generator-choice lemma that is absent from
Mathlib (§3.6). Enlarging the finite exception set is costless downstream
(§5). Two exclusions are genuinely necessary, not proof artifacts:
$p$ odd/$p\nmid 2l$, and $p\nmid k$ — e.g. $m=n=1$, $k=36$ gives $K_{m,n}=\mathbb Q$,
which splits at $p=3$, while $36^{(p-1)/2}\equiv0\not\equiv1$; without
$p\nmid k$ the stated equivalence is **false**.

---

## 1. Construction options

### 1.1 Route (a) — COMPLETE: intermediate field of $\mathbb C$ 【RECOMMENDED】

Exact definition (all of this elaborates; §App. A):

```lean
noncomputable def zetaC (l : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (2 * l))
noncomputable def alphaC (m : ℕ) : ℂ :=
  Complex.exp (Complex.log 4 / ((2 * m : ℕ) : ℂ))
noncomputable def betaC (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.log (k : ℂ) / ((2 * n : ℕ) : ℂ))
noncomputable def KMN (m n : ℕ) (k : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {zetaC (Nat.lcm m n), alphaC m, betaC n k}
-- the number field is the coercion type ↥(KMN m n k)
```

Roots (scratch-proved): `IsPrimitiveRoot (zetaC l) (2*l)` for $l\ne0$ is
`Complex.isPrimitiveRoot_exp (2*l) _` (`Mathlib/RingTheory/RootsOfUnity/Complex.lean:92`;
`simpa [zetaC]` aligns the cast $(\uparrow(2*l):\mathbb C)$ with $2*(\uparrow l)$).
$(\alpha_C)^{2m}=4$ and $(\beta_C)^{2n}=(k:\mathbb C)$ come from the uniform
lemma, proved in scratch for any $a\ne0$, $N\ne0$:
$(\exp(\log a/N))^N=a$, via `Complex.exp_nat_mul`
($\exp(\uparrow N\cdot x)=(\exp x)^N$), `mul_div_cancel₀`, `Complex.exp_log`
(`Analysis/SpecialFunctions/Complex/Log.lean:41`). Two elaboration traps
found and fixed in scratch: (1) the defs must be `noncomputable`;
(2) write the denominator as the nat-cast `((2*m : ℕ) : ℂ)` so it matches
`exp_nat_mul`'s $\uparrow(2m)$ on the nose.

The brief's suggestion $\alpha=\exp(\log 4/2m)$ as a *positive real* root
also checks in scratch:
$(\exp((\log 4/2m:\mathbb R):\mathbb C))^{2m}=4$ via `Complex.ofReal_exp`,
`Real.exp_log`. It is **not needed** and does not extend to $\beta$ when
$k<0$ (no real root of $x^{2n}=k<0$ exists); the uniform principal-branch
choice above works for all $k\ne0$ in one proof. Note for later use:
$\alpha_C$ *is* the positive real root, since
$\log(4:\mathbb C)=\uparrow(\log4)$ (`Complex.ofReal_log`,
`Complex/Log.lean:71`, needs $0\le4$) and
$\exp(\uparrow x)=\uparrow(\exp x)$ (`Complex.ofReal_exp`) — a `simp` lemma
if ever needed, but the field/residue arguments below never use positivity.

Integrality (scratch-proved): `IsIntegral ℚ (zetaC l)` from
`IsPrimitiveRoot.isIntegral` (which is over $\mathbb Z$:
`IsPrimitiveRoot μ n → 0 < n → IsIntegral ℤ μ`, #check-verified) followed by
`IsIntegral.tower_top (A := ℚ)`. `IsIntegral ℚ (alphaC m)` /
`(betaC n k)` via the explicit monic polynomials $X^{2m}-C(4:\mathbb Q)$ /
$X^{2n}-C(k:\mathbb Q)$ (`monic_X_pow_sub_C`) and the power lemmas;
for $\beta$ the cast $\mathrm{algebraMap}\ \mathbb Q\ \mathbb C\ (k:\mathbb Q)=(k:\mathbb C)$
is closed by `simp` after `eval₂_*` rewriting (this exact simp shape was
the one that worked).

**`NumberField` instance.** There is **no** automatic instance:
`NumberField.of_intermediateField` (`Mathlib/NumberTheory/NumberField/Basic.lean:72`)
requires `[NumberField K] [NumberField L] [Algebra K L] (E : IntermediateField K L)`,
inapplicable with $L=\mathbb C$ ($\mathbb C$ is not a number field). The
manual route works and is scratch-verified:

```lean
theorem numberField_KMN {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    NumberField (KMN m n k) := by
  have hfin : FiniteDimensional ℚ (KMN m n k) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => ...)  -- 3 cases above
  haveI := hfin
  exact NumberField.of_module_finite ℚ _
```

`IntermediateField.finiteDimensional_adjoin`
(`Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean:617`:
`{S : Set L} [Finite S] → (∀ x ∈ S, IsIntegral K x) → FiniteDimensional K (adjoin K S)`)
fires directly: the `Finite {ζ,α,β}` instance is synthesized automatically
(scratch-verified). `NumberField.of_module_finite`
(`NumberField/Basic.lean:65`: `[NumberField K] [Algebra K L] [Module.Finite K L]`)
then applies with $K=\mathbb Q$ (`FiniteDimensional` supplies `Module.Finite`).
Ship this as a theorem, not a global instance (the hypotheses $m,n,k\ne0$
are data); downstream use `haveI := numberField_KMN hm hn hk`. Note the
class itself is just the Prop bundle `[CharZero K] [FiniteDimensional ℚ K]`
(`NumberField/Basic.lean:43-45`).

**Tower packaging inside $\mathrm{KMN}$ (important).** Do not try to use
$\mathbb Q\langle\zeta\rangle\le\mathbb C$ and $\mathrm{KMN}\le\mathbb C$ as
a tower of *types*: scratch shows `Algebra ↥E ↥E'` for `E ≤ E'` intermediate
fields of $\mathbb C$ is **not** synthesized (only
`(IntermediateField.inclusion h).toAlgebra` works manually). Instead define
the tower inside the type $\uparrow(\mathrm{KMN}\ m\ n\ k)$:

```lean
-- ζK αK βK : ↥(KMN m n k), the elements ⟨zetaC _, subset_adjoin _ _ (by simp)⟩, etc.
Fcyc : IntermediateField ℚ (KMN m n k) := ℚ⟮ζK⟯
Fα   : IntermediateField ℚ (KMN m n k) := ℚ⟮ζK, αK⟯
```

Then `Algebra Fcyc (KMN …)`, `Algebra (𝓞 Fcyc) (𝓞 (KMN …))`,
`IsScalarTower ℤ (𝓞 Fcyc) (𝓞 (KMN …))`, `Module.Flat (𝓞 Fcyc) (𝓞 (KMN …))`,
`Module.Finite`, `Algebra.IsIntegral`, and both `LiesOver` instance
directions for $\mathfrak P=\mathfrak p.\mathrm{under}\ (\mathcal O F)$ were
**all synthesized by `inferInstance` in scratch** for an abstract
`(F : IntermediateField ℚ K)` over a number field $K$ — this is the single
most valuable instance fact in this audit: the ramification/inertia tower
lemmas of §3.3 apply with zero plumbing once the internal packaging is used.

`IsCyclotomicExtension {2l} ℚ Fcyc`: via
`IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin`
(`Mathlib/NumberTheory/Cyclotomic/Basic.lean:939`:
`IsCyclotomicExtension {n} K F ↔ F = adjoin K {ζ}`), with $\zeta_K$
primitive transported from $\mathbb C$ by
`IsPrimitiveRoot.map_of_injective` along the (injective) coercion.
Scratch verified the $\mathbb C$-form directly:
`IsCyclotomicExtension {2*l} ℚ (adjoin ℚ {zetaC l})` and
$\mathrm{finrank}_{\mathbb Q}\mathbb Q(\zeta_{2l})=\varphi(2l)$ via
`IsCyclotomicExtension.Rat.finrank` (`NumberField/Cyclotomic/Basic.lean:46`).

### 1.2 Route (b) — `CyclotomicField (2l) ℚ` + adjoin in `AlgebraicClosure ℚ`

Shape: $F:=\mathtt{CyclotomicField}\ (2l)\ \mathbb Q$
(`= (cyclotomic (2l) ℚ).SplittingField`,
`Mathlib/NumberTheory/Cyclotomic/Basic.lean:652`); choose
$\varphi:F→ₐ[\mathbb Q]\mathrm{AlgebraicClosure}\ \mathbb Q$
(`IsAlgClosed.lift`, `FieldTheory/IsAlgClosed/Basic.lean:365` — applicable
since $F/\mathbb Q$ is algebraic and `AlgebraicClosure ℚ` is alg. closed);
put the `Algebra F (AlgebraicClosure ℚ)` from $\varphi$; pick roots
$\alpha',\beta'$ in `AlgebraicClosure ℚ` of $X^{2m}-4$, $X^{2n}-k$ over $F$
(e.g. `IsAlgClosed.exists_pow_nat_eq`, `IsAlgClosed/Basic.lean:81`);
$K:=\mathrm{adjoin}\ F\ \{\alpha',\beta'\}$ inside `AlgebraicClosure ℚ`.

Instance audit (scratch): `NumberField (CyclotomicField (2*l) ℚ)` **is**
synthesized (`Cyclotomic/Basic.lean:705` instance), but
`IsCyclotomicExtension {2*l} ℚ (CyclotomicField (2*l) ℚ)` is **not**
synthesized by `inferInstance` even with `[NeZero l]` and explicit
`haveI : NeZero (2*l)`, `haveI : NeZero (((2*l:ℕ)):ℚ)` — the term
`CyclotomicField.isCyclotomicExtension (2*l) ℚ`
(`Cyclotomic/Basic.lean:672`, needs `[NeZero n] [NeZero (n:K)]`) must be
supplied by hand (the unconditional `[CharZero K]` instance at `:700` is by
matching on $n$ and does not fire for composite $2l$). With that `haveI`,
`Rat.finrank`, `IsCyclotomicExtension.exists_isPrimitiveRoot`
(`Cyclotomic/Basic.lean:77`-field), and `Rat.inertiaDeg_eq_of_not_dvd` all
apply (scratch-verified).

Advantages over (a): $F$ is an abstract type, so the cyclotomic ideal
lemmas apply to $F$ itself with no internal packaging; `NumberField` for
$K$ is `NumberField.of_module_finite F K` (finite adjoin of integral roots).
Normality over $\mathbb Q$ can be proved in the normal ambient
`AlgebraicClosure ℚ` via `IntermediateField.normal_iff_forall_map_le'`
(`FieldTheory/Normal/Closure.lean:277`, needs `[Normal ℚ (AlgebraicClosure ℚ)]`,
available). Disadvantages: everything depends on the chosen $\varphi$;
$\zeta':=\varphi(\zeta_F)$ primitivity transport; every concrete element
identity must be transported across $\varphi$. **Verdict: viable fallback,
strictly more choice plumbing than (a).** Only advantage not shared by (a):
none that survives §1.1's internal packaging.

### 1.3 Route (c) — abstract splitting field

$K:=P.\mathrm{SplittingField}$ for
$P=(X^{2l}-1)(X^{2m}-4)(X^{2n}-k)\in\mathbb Q[X]$.
`Polynomial.SplittingField.splits`/`instNormal` exist,
`IsSplittingField.finiteDimensional`
(`FieldTheory/SplittingField/IsSplittingField.lean:126`) gives
`NumberField` via `of_module_finite`, and roots are available via
`rootOfSplits`/`IsSplittingField.lift`. But (i) separability of the product
is not automatic (§2.2 — $P$ need not even be separable), and (ii) the
generators $\alpha,\beta,\zeta$ are non-canonical choices whose relations
must be re-derived. **Not recommended.**

### 1.4 Comparison

| Criterion | (a) $\mathbb C$-adjoin | (b) CyclotomicField + AlgClosure | (c) SplittingField $P$ |
|---|---|---|---|
| Concrete $\zeta,\alpha,\beta$ with proved power laws | ✓ scratch | via $\varphi$, transported | via `rootOfSplits` choices |
| `NumberField` | manual 1 lemma (scratch ✓) | instances ✓ (after `haveI`) | manual from `finiteDimensional` |
| `IsCyclotomicExtension` for $F$ | singleton criterion (scratch ✓) | explicit term, not `inferInstance` | transport needed |
| Tower $\mathcal O F\subseteq\mathcal O K$ instances | ✓ synth (internal packaging) | ✓ synth (abstract $F\le K$) | ✓ synth |
| `IsGalois` proof | Normal route, parameter-free (§2.1) | similar, in AlgClosure | needs $P$ separable (false in general) |
| Choice dependence | none (exp/log formulas) | choice of $\varphi$ | choice of roots |

---

## 2. Galois: `IsGalois ℚ K_{m,n}`

### 2.1 Recommended proof: normality via generator splitting (parameter-free)

Two generic lemmas, both scratch-verified (over base $\mathbb Q$ as stated;
the proofs are verbatim over a general base $F$ with ambient $\mathbb C$ —
see the generalization note below):

**(S1) Radical generators have splitting minimal polynomials.**
For $E\le\mathbb C$ an intermediate field, $r,\eta\in\mathbb C$,
$\eta$ a primitive $N$-th root of unity ($N\ne0$), $r^N=(a:\mathbb C)$,
$a\in\mathbb Q\setminus\{0\}$, $r,\eta\in E$:
$(\mathrm{minpoly}_{\mathbb Q}\,r)$ splits over $E$.
Proof (scratch, ~35 lines): $(X^N-Ca)$ splits over $E$ by
`IntermediateField.splits_of_splits` (`SplittingField/IsSplittingField.lean:159`)
— splits over $\mathbb C$ by `IsAlgClosed.splits` (class field,
`IsAlgClosed/Basic.lean:63`), and every root in $\mathbb C$ lies in $E$:
$x^N=a\Rightarrow (x/r)^N=1\Rightarrow x/r=\eta^j$
(`IsPrimitiveRoot.eq_pow_of_pow_eq_one`, `RootsOfUnity/PrimitiveRoots.lean:572`);
then `Splits.of_dvd` with `minpoly.dvd` and `X_pow_sub_C_ne_zero`.

Apply three times with $E=\mathrm{KMN}$: $\zeta$ ($r=\eta=\zeta_C$, $N=2l$, $a=1$);
$\alpha$ ($\eta=\zeta_C^{\,l/m}$, primitive by `IsPrimitiveRoot.pow`
(`PrimitiveRoots.lean:263`: `0 < n → IsPrimitiveRoot ζ n → n = a*b →
IsPrimitiveRoot (ζ^a) b`) with $2l=(l/m)(2m)$ from $m\mid l$;
$\eta\in E$ by `pow_mem`); $\beta$ similarly with $\zeta_C^{\,l/n}$.

**(S2) Adjoin of splitting generators is Galois.**
`IntermediateField.splits_of_mem_adjoin`
(`FieldTheory/Normal/Basic.lean:120`: if every $x\in S$ is integral and its
minpoly splits in $L$, so does every element of $\mathrm{adjoin}$) gives
$\mathrm{Splits}$ for all minpolys of elements of $E$; transporting
`minpoly` from $\uparrow E$ to $\mathbb C$
(`IntermediateField.minpoly_eq`) yields `Normal ℚ ↥E` by `normal_iff`
(`FieldTheory/Normal/Defs.lean:45`); `Algebra.IsSeparable ℚ ↥E` is
synthesized (finite over the perfect field $\mathbb Q$ — scratch-verified
under `[FiniteDimensional ℚ E]`); conclude by `isGalois_iff`
(`FieldTheory/Galois/Basic.lean:60`). Scratch lemma (statement):
`isGalois_of_splits (hE : E = adjoin ℚ S) (hS : ∀ x ∈ S, IsIntegral ℚ x ∧
((minpoly ℚ x).map (algebraMap ℚ E)).Splits) [FiniteDimensional ℚ E] :
IsGalois ℚ E` — compiles as stated.

*Generalization needed later:* (S1)–(S2) over a general base $F$ (for
$K_{m,n}/F$ and the subfields $K^{(q)}$ of §4) — replace $\mathbb Q$ by $F$
throughout; the only $\mathbb Q$-specific input is `IsAlgClosed.splits` in
the ambient $\mathbb C$, which is base-independent. This generalization
should be done once, over $F$, in the Phase 47 file (scratch verified the
$\mathbb Q$ instance of the pattern).

### 2.2 The splitting-field route and why to avoid it as primary

Inventory (all exist): `IsGalois.of_separable_splitting_field`
(`Galois/Basic.lean:559`: `[p.IsSplittingField F E] → p.Separable → IsGalois F E`);
`IntermediateField.adjoin_rootSet_isSplittingField` and
`IntermediateField.isSplittingField_iff` (`IsSplittingField.lean:194/185`);
`Polynomial.IsSplittingField.mul` (tower product, `IsSplittingField.lean:94`);
`Polynomial.separable_X_pow_sub_C` (`FieldTheory/Separable.lean:411`);
`Polynomial.Separable.mul` (`Separable.lean:186`, needs `IsCoprime`).
There is **no** lemma of the guessed form
`IntermediateField.isGalois_adjoin_of_isSplittingField` (grep: no hits).

The obstruction is real: for $P=(X^{2l}-1)(X^{2m}-4)(X^{2n}-k)$,
`Separable.mul` needs pairwise coprimality, i.e. no common root, i.e.
$4^{l/m}\ne k^{l/n}$ etc. in $\mathbb Q$. This fails e.g. at $k=4$, $m=n=1$
($P$ has the repeated factor $X^2-4$; $K_{1,1}=\mathbb Q$ is still Galois).
For the five Phase 43 values of $k$ coprimality holds by an easy valuation/
sign check, but §2.1 is parameter-free and shorter. (*Remark:* towers of
Galois extensions need not be Galois in general, so `IsGalois ℚ F` +
`IsGalois F K` does **not** yield `IsGalois ℚ K$; normality over $\mathbb Q$
must be proved directly — §2.1 does exactly this, using only that every
$\mathbb Q$-conjugate of each generator ($\zeta^r$, $\alpha\mu_{2m}$,
$\beta\mu_{2n}$) already lies in $K$ because $\mu_{2l}\subseteq K$.)

---

## 3. Splitting characterization (iii)

### 3.1 Statement to prove (recommended form)

Let $F=\mathbb Q\langle\zeta_K\rangle\subseteq K_{m,n}$ (internal packaging,
§1.1), $l=\mathrm{lcm}(m,n)$. For an odd prime $p$ define the *level
predicate* (the filter condition inside `levelCountFour`,
`Phase41UB.lean:136-138`, at the single prime $p$):

$$\mathrm{Level}_{m,n,k}(p):\quad m\mid t\ \wedge\ n\mid t\ \wedge\
(4:\mathbb Z/p)^{t/m}=1\ \wedge\ (k:\mathbb Z/p)^{t/n}=1,
\qquad t=\tfrac{p-1}{2}.$$

**Theorem (target).** Assume $m,n\ge1$, $k\ne0$, $p$ prime, $p\nmid 2lk$,
$(p:\mathbb Z)\nmid\mathrm{discr}(K_{m,n})$, and $p$ divides neither of the
two fixed conductor denominators $d_\alpha,d_\beta$ of §3.6. Then
$\mathrm{splitCompletely}\,(K_{m,n})\,p \iff \mathrm{Level}_{m,n,k}(p)$.

Arithmetic bridge (elementary, ~20 lines): for odd $p$,
$2l\mid p-1 \iff l\mid t$; and under $m\mid t$,
$(p-1)/(2m)=t/m$ (`Nat.div_div_eq_div_mul`); so $\mathrm{Level}$ is
equivalent to the brief's form
$p\equiv1\ (2l)\ \wedge\ 4^{(p-1)/2m}\equiv1\ \wedge\ k^{(p-1)/2n}\equiv1$.

### 3.2 Cyclotomic step — DONE in Mathlib

`Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.lean` proves exactly the
needed formulas for an abstract number field $K$ with
`[IsCyclotomicExtension {m} ℚ K]`, `[Fact p.Prime]`, prime $\mathfrak P$
lying over $p$:

- `IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd` (`:293`):
  $\neg p\mid m \Rightarrow \mathfrak P.\mathrm{inertiaDeg}\ \mathbb Z
  =\mathrm{orderOf}\,(p:\mathbb Z/m)$;
- `IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd` (`:309`): $=1$;
- general forms `inertiaDeg_eq` (`:409`), `ramificationIdxIn_eq` (`:405`)
  via $n=p^{k+1}m$ — not needed under our exclusions.

Signatures were #check-verified: `(p) (K) (P)` explicit, `[Fact p.Prime]`,
`[P.IsPrime] [P.LiesOver (span {(p:ℤ)})]`, `[NeZero m]`,
`[IsCyclotomicExtension {m} ℚ K]`, hypothesis `¬p∣m`. Scratch verified the
application at $K=\mathtt{CyclotomicField}\ (2l)\ \mathbb Q$ (needs the
explicit `haveI` of §1.2); for $F\subseteq K_{m,n}$ the
`IsCyclotomicExtension` instance comes from §1.1 instead.

Remaining glue (scratch-proved, ~25 lines):
$\mathrm{orderOf}\,(p:\mathbb Z/N)=1 \iff N\mid p-1$ when $p$ is prime,
$p\nmid N$ — via `ZMod.unitOfCoprime`, `orderOf_injective` with
`Units.coeHom_injective` (the same pattern as `Cyclotomic/Ideal.lean:302`),
`orderOf_eq_one_iff` (Monoid, #check-verified), `ZMod.natCast_eq_natCast_iff`,
`Nat.modEq_iff_dvd'`. ($N\ne0$ is not even needed: $p\nmid N$ excludes
$N=0$.)

### 3.3 Tower multiplicativity — DONE, instances synth

For $\mathbb Z\subseteq\mathcal O F\subseteq\mathcal O K_{m,n}$ and
$\mathfrak p\mid\mathfrak P\mid p$:

- `Ideal.inertiaDeg_tower`
  (`Mathlib/RingTheory/RamificationInertia/Inertia.lean:130`):
  $f_{\mathfrak p/\mathbb Z}=f_{\mathfrak P/\mathbb Z}\cdot f_{\mathfrak p/\mathcal O F}$
  — no flatness hypothesis;
- `Ideal.ramificationIdx_tower`
  (`RingTheory/RamificationInertia/Ramification.lean:287`): same for $e$,
  **needs** `[Module.Flat S T]` — synthesized for
  $S=\mathcal O F$, $T=\mathcal O K_{m,n}$ (scratch TowerTests, §1.1);
  also `ramificationIdx_below_dvd`/`inertiaDeg_below_dvd` there.

`LiesOver` transitivity instances (e.g.
$\mathfrak p.\mathrm{LiesOver}\ (\mathfrak p.\mathrm{under}\ \mathcal O F)$
and $(\mathfrak p.\mathrm{under}\ \mathcal O F).\mathrm{LiesOver}\ \mathrm{span}\{p\}$)
are likewise synthesized from $\mathfrak p$ over $p$ (scratch). In the
*reverse* direction we can sidestep $e$-tower entirely: $p\nmid\mathrm{discr}$
gives $e_{\mathfrak p/\mathbb Z}=1$ directly, via
`NumberField.not_dvd_discr_iff_forall_mem` +
`Ideal.ramificationIdx_eq_one_of_isUnramifiedAt` — exactly the combination
already compiled in the project at `Phase45Isolation.lean:88-99`
(`dvd_discr_of_two_le_ramificationIdx`). Galois-group variants
(`Ideal.inertiaDegIn_mul_inertiaDegIn`, `ramificationIdxIn_mul_ramificationIdxIn`,
`NumberTheory/RamificationInertia/Galois.lean:191/200`) exist as fallback
but are not needed. Membership $\leftrightarrow$ `LiesOver` conversion is
already in the project: `mem_liesOver_span_iff` (`Phase45Isolation.lean:80`).

### 3.4 The $\mathbb Z/p$ power criterion — proved in scratch

**Lemma (scratch-proved).** For prime $p$, $N\mid p-1$, $0<N$, $a\in\mathbb Z/p$,
$a\ne0$: $(\exists x,\ x^N=a)\iff a^{(p-1)/N}=1$.

Proof adapts `FiniteField.unit_isSquare_iff`
(`Mathlib/FieldTheory/Finite/Basic.lean:819`) verbatim with $2$ replaced by
$N$: generator $g$ of $(\mathbb Z/p)^\times$ (`IsCyclic.exists_generator`;
cyclicity of finite-field units is an instance), $a=g^n$,
$\mathrm{orderOf}\,g=p-1$ (`orderOf_eq_card_of_forall_mem_zpowers`,
`Nat.card_units`, `ZMod.card`), Fermat (`FiniteField.pow_card_sub_one_eq_one`).
~40 lines; compiles in scratch as `exists_pow_zmod_iff`.

Also needed in §3.5: a primitive $N$-th root in $\mathbb Z/p$ when $N\mid p-1$
— take $g^{(p-1)/N}$ for a generator $g$; primitivity is
`orderOf_pow_orderOf_div` (`Mathlib/GroupTheory/OrderOfElement.lean:409`) /
`orderOf_pow'` (`:400`) plus `IsPrimitiveRoot`$\,\iff\,$orderOf characterization.
~15 lines, not yet scratch-checked.

### 3.5 The Kummer step — the one genuinely new lemma (G1)

Mathlib has **no** Kummer splitting criterion: `FieldTheory/KummerExtension.lean`
contains no Frobenius/prime-splitting content (grep `Frobenius`: no hits),
and there is no `IsKummerExtension` class (grep: no hits). The right tool
is the **Kummer–Dedekind theorem**, which exists in general form:

- `KummerDedekind.quotMapEquivQuotQuotMap`
  (`Mathlib/NumberTheory/KummerDedekind.lean:78`):
  $S/I S \cong (R/I)[X]/(\mathrm{minpoly}_R\,x)$ when the conductor is
  coprime to $I$ (`(conductor R x).comap (algebraMap R S) ⊔ I = ⊤`);
- `KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk` (`:104`):
  prime factors of $IS$ ↔ distinct irreducible factors of
  $\mathrm{minpoly}_R(x)\bmod I$;
- `KummerDedekind.emultiplicity_factors_map_eq_emultiplicity` (`:120`):
  multiplicities correspond.

The $\mathbb Z$-specialization is fully packaged in
`Mathlib/NumberTheory/NumberField/Ideal/KummerDedekind.lean`:
`NumberField.RingOfIntegers.exponent` (`:66`),
`NumberField.Ideal.primesOverSpanEquivMonicFactorsMod` (`:194`) and the
formulas `inertiaDeg_..._apply` (`:294`, $f=\deg$ factor) and
`ramificationIdx_..._apply` (`:305`, $e=$ multiplicity), whose proofs are
the templates to relativize ($R=\mathcal O F$, $S=\mathcal O E$):
$f$ via `Ideal.inertiaDeg_eq_of_isMaximal` + the double-quotient equiv
(`ZModXQuotSpanEquivQuotSpanPair`, `:145`) +
`finrank_quotient_span_eq_natDegree` (`RingTheory/AdjoinRoot.lean:831`);
$e$ via `IsDedekindDomain.ramificationIdx_eq_multiplicity`
(`RingTheory/RamificationInertia/Ramification.lean:240`) +
`emultiplicity_factors_map_eq_emultiplicity`.

**Lemma R (relative radical step; to prove, est. 250–400 lines).**
Let $F\subseteq E$ be number fields (in our application abstract fields with
$\mathcal O F\subseteq\mathcal O E$), $\alpha\in\mathcal O E$ with
$F\langle\alpha\rangle=E$, $\alpha^N=\mathrm{algebraMap}\ a$, $a\in\mathcal O F$,
$N\ge1$. Let $\mathfrak P$ be a prime of $\mathcal O F$ over the rational
prime $p$, with $f_{\mathfrak P/\mathbb Z}=1$, $p\nmid N$, $a\notin\mathfrak P$,
and conductor coprime to $\mathfrak P$ (§3.6). Then

$$\bigl(\forall\mathfrak p\mid\mathfrak P\text{ in }E:\
e_{\mathfrak p/\mathcal O F}=f_{\mathfrak p/\mathcal O F}=1\bigr)
\iff \exists\,\bar\alpha\in\mathcal O F/\mathfrak P,\
\bar\alpha^{\,N}=\bar a .$$

Proof: (i) relativized $f$/$e$ formulas above give
$\forall\mathfrak p\mid\mathfrak P\ (e=f=1)\iff
\mathrm{minpoly}_{\mathcal O F}(\alpha)\bmod\mathfrak P$ is a product of
distinct linear factors over $\kappa=\mathcal O F/\mathfrak P$.
(ii) $\mathrm{minpoly}_{\mathcal O F}(\alpha)\mid X^N-Ca$ in
$(\mathcal O F)[X]$ (`minpoly.dvd`), hence mod $\mathfrak P$ divides
$X^N-\bar a$ (`map_dvd_map'`). Forward: a linear factor gives a root
$\bar\alpha\in\kappa$. Reverse: if $\bar\alpha^N=\bar a$ in $\kappa$ and
$\kappa$ has a primitive $N$-th root (from $\kappa\cong\mathbb Z/p$, §3.4,
transported by `IsPrimitiveRoot.map_of_injective`), then
$X^N-\bar a=\prod_i(X-\zeta^i\bar\alpha)$
(`X_pow_sub_C_eq_prod`, `KummerExtension.lean:86` — stated for any comm.
ring domain, applies to $\kappa$), separable since $p\nmid N$, $\bar a\ne0$
(`separable_X_pow_sub_C`); a monic divisor of a separable split polynomial
splits separably (`Splits.of_dvd`, `Separable.of_dvd`).
(iii) $\kappa\cong\mathbb Z/p$ identification: $f_{\mathfrak P/\mathbb Z}=1$
gives $\mathrm{finrank}_{\mathbb Z/p}\kappa=1$ by
`Ideal.inertiaDeg_eq_of_isMaximal` (`Inertia.lean:121`) transported along
`Int.quotientSpanNatEquivZMod` (`Algebra.finrank_eq_of_equiv_equiv`, as in
the template at `KummerDedekind(Ideal).lean:249`); finrank $1$ gives
bijectivity of the algebra map
(`Algebra.finrank_eq_one_iff_bijective_algebraMap`,
`LinearAlgebra/Dimension/FreeAndStrongRankCondition.lean:291`). Transport
$\bar\alpha\leftrightarrow x\in\mathbb Z/p$ along it; conclude with §3.4.

Applied twice: $F\subseteq F_\alpha=F\langle\alpha\rangle$ with
$a=4$, $N=2m$ ($\bar a\ne0$ as $p$ odd); then
$F_\alpha\subseteq K_{m,n}$ with $a=k$, $N=2n$ ($p\nmid k$ assumed).
Note $\alpha\in\mathcal O F_\alpha$: $\alpha$ satisfies the monic
$X^{2m}-4$ over $\mathbb Z$, so it defines an element of
$\mathcal O F_\alpha$ (integral closure subtype) directly.

**Assembly.** *Forward:* pick one $\mathfrak p\mid p$ in $K_{m,n}$
(`exists_maximal_ideal_liesOver_of_isIntegral`, `RingTheory/Ideal/GoingUp.lean:370`;
${\mathfrak p}.\mathrm{under}$ chains per §3.3). Tower-multiplicativity of
$f$ gives $f_{\mathfrak P/\mathbb Z}=1$, hence $2l\mid p-1$ (§3.2), and
$f_{\mathfrak p_\alpha/\mathcal O F}=f_{\mathfrak p/\mathcal O F_\alpha}=1$
(each divides $1$; also $f_{\mathfrak P_2/\mathbb Z}
=f_{\mathfrak P/\mathbb Z}f_{\mathfrak P_2/\mathcal O F}=1$ for
$\mathfrak P_2=\mathfrak p.\mathrm{under}\ \mathcal O F_\alpha$, supplying
Lemma R's hypothesis at the second step), hence roots for $4$ and $k$ (§3.5), hence the power
conditions (§3.4) and $m,n\mid t$. *Reverse:* $2l\mid p-1$ gives
$e=f=1$ over $\mathcal O F$ (§3.2); level conditions give roots in
$\mathbb Z/p$ (§3.4), hence $e=f=1$ in both Kummer steps (§3.5) for every
$\mathfrak p\mid p$; total $f=1$ by tower, total $e=1$ by $p\nmid\mathrm{discr}$
(§3.3). This is `splitCompletely` by definition. Est. assembly 100–150 lines
given Lemma R.

### 3.6 Conductor exceptions — why $p\nmid\mathrm{discr}$ does not suffice (G2)

Kummer–Dedekind needs `(conductor R x).comap ⊔ 𝔓 = ⊤`
(`KummerDedekind.lean:105`). Mathlib has **no** lemma that a conductor is
nonzero (grep `conductor_ne_bot`/`conductor ≠ ⊥`: no hits); over $\mathbb Z$
the packaged notion is `NumberField.RingOfIntegers.exponent`
(`NumberField/Ideal/KummerDedekind.lean:66`, defined as $0$ if no conductor
exists — uselessly $0$ a priori). 

**Lemma C1 (to prove, est. 50–80 lines).** For $x\in\mathcal O E$ integral
over a Dedekind domain $R=\mathcal O F$ with $F(x)=E$: there exists
$0\ne d\in R$ with $d\cdot\mathcal O E\subseteq R[x]$ (i.e.
$d\in\mathrm{comap}(\mathrm{algebraMap})\ \mathrm{conductor}$).
Proof: $\mathcal O E$ is a finite $R$-module; take generators $s_i$; each
$s_i\in E=F(x)$ is a fraction of elements of $R[x]$ (`IsFractionRing`
denominators); clear denominators by the product $d$.

The exceptional rational primes for the $\alpha$-step are then those
dividing $\mathrm{Norm}_{F/\mathbb Q}(d_\alpha)\ne0$ (if $\mathfrak P$ is
exceptional then $d_\alpha\in\mathfrak P$, so $p\mid\mathrm{Norm}(d_\alpha)$):
a **finite, explicitly bounded** set. Same for $\beta$.

Why this cannot be replaced by $p\nmid\mathrm{discr}$: $\mathcal O F[\alpha]$
can be a non-maximal order at unramified primes. Concrete obstruction:
$\mathbb Q(\sqrt5)$, $\mathbb Z[\sqrt5]\subsetneq\mathcal O=\mathbb Z[(1+\sqrt5)/2]$
has index $2$; $2$ is unramified in the field ($\mathrm{discr}=5$) but
divides the conductor. For such a prime the Kummer–Dedekind conclusion for
the generator $\sqrt5$ *fails* (minpoly mod $2$ is $X^2-5\equiv X^2+1=(X+1)^2$
over $\mathbb F_2$, a repeated factor, although $2$ is unramified). The
mathematical statement (iii) under only $p\nmid2lk$ would require choosing,
for each such $\mathfrak P$, a different generator (e.g. a scaled/shifted
primitive element prime to the conductor at $\mathfrak P$) — a
Dedekind-style existence lemma absent from Mathlib (the
`exponent` API only *characterizes*, `exponent_eq_one_iff`,
`KummerDedekind(Ideal).lean:70`). **Recommendation: enlarge the exception
set; downstream densities are unchanged (§5).**

### 3.7 What is *not* available (Frobenius route)

No Frobenius-element splitting criterion exists: no `IsKummerExtension`
class, no Frobenius content in `KummerExtension.lean`, and Hilbert theory
(`NumberTheory/RamificationInertia/HilbertTheory.lean:80/91`
decomposition/inertia rings; `Galois.lean:284`
$|\mathrm{Stab}|=|\mathrm{inertia}|\cdot f$) characterizes $e,f$ by group
orders but never names a Frobenius element as $(p\bmod N,$ power-residue
symbols$)$. A Frobenius-based proof would have to build that identification
from scratch — strictly longer than §3.5. (`AlgHom.IsArithFrobAt` exists at
the residue-field level, `RingTheory/Frobenius.lean`, but without the
Galois-group interface needed here.)

**Feasibility verdict for (iii): ≤ 1 phase**, conditional on the enlarged
exception set. Everything except Lemma R + Lemma C1 is either in Mathlib
(§3.2, §3.3) or already scratch-proved (§3.4, §3.2 glue).

---

## 4. Degree formula (iv)

### 4.1 The easy part: tower formula

$\mathrm{finrank}_{\mathbb Q}K_{m,n}
=\varphi(2l)\cdot[K_{m,n}:F]$: `Module.finrank_mul_finrank`
(#check-verified signature) with the synthesized finite-dimensionality
instances of §1.1, and $[F:\mathbb Q]=\varphi(2l)$ by
`IsCyclotomicExtension.Rat.finrank` (scratch-verified for both the
$\mathbb C$-adjoin and `CyclotomicField` packaging). Note
`IsCyclotomicExtension.finrank` (`NumberTheory/Cyclotomic/PrimitiveRoots.lean:177`,
needs `Irreducible (cyclotomic n K)`) is the general-base version;
`Polynomial.cyclotomic.irreducible_rat` supplies it over $\mathbb Q$.

### 4.2 What Mathlib's Kummer theory actually gives

`Mathlib/FieldTheory/KummerExtension.lean` is **single-generator,
odd-partial, irreducible-only**:

- `X_pow_sub_C_splits_of_isPrimitiveRoot` (`:67`), `X_pow_sub_C_eq_prod` (`:86`);
- irreducibility criteria for **odd** $n$ and odd prime powers only:
  `irreducible_X_pow_sub_C_of_prime_pow_of_ne_two` (`:157`),
  `irreducible_X_pow_sub_C_iff_forall_prime_of_odd` (`:139`); explicit
  TODOs: "criteria for even $n$" (`:48`), "generalize to $p=2$" (`:156`);
- for an *irreducible* $X^n-a$ splitting field $L/K$ with primitive roots:
  `IsSplittingField` structure (`isSplittingField_AdjoinRoot_X_pow_sub_C`, `:337`),
  $\mathrm{Gal}\cong\mu_n$ (`autEquivRootsOfUnity`, `:417`),
  $\mathrm{Gal}\cong\mathbb Z/n$ (`autEquivZmod`, `:450`),
  `IntermediateField.adjoin_root_eq_top_of_isSplittingField` (`:391`),
  `isGalois_of_isSplittingField_X_pow_sub_C` (`:476`),
  `finrank_of_isSplittingField_X_pow_sub_C` (`:480`, $=n$);
- `isCyclic_tfae` (`:582`): cyclic ⟺ radical splitting field, single generator.

None of this computes $[F(\alpha):F]$ when $X^N-a$ is *reducible* over $F$
(the generic case here: $4$ is already a square in $\mathbb Q$), and there
is no multi-generator correspondence $F^\times/(F^\times)^N$-subgroups
⟷ extensions (grep `IsKummerExtension`: no hits). The whole of §4.3–4.6 is
new formalization, following Phase 43 S1 §3.

### 4.3 Lemma D1: single-generator degree = Kummer order (G4, est. 120–180 lines)

**Statement.** Let $F$ be a field, $E=F\langle\alpha\rangle$,
$\alpha^N=a\in F$, $a\ne0$, $\eta\in F$ primitive $N$-th root, $\alpha\ne0$.
Then $[E:F]=\min\{t>0:\alpha^t\in F\}
=\min\{t>0:\exists x\in F,\ x^N=a^t\}$ (the order of $[a]$ in
$F^\times/(F^\times)^N$).

Proof: $d:=[E:F]=(\mathrm{minpoly}_F\alpha).\mathrm{natDegree}$
(`IntermediateField.adjoin.finrank`: $F\langle\alpha\rangle$ finrank =
`minpoly` degree for integral $\alpha$). $\mathrm{minpoly}\mid X^N-a$ splits
in $E$ (roots $\alpha\eta^i$; (S1) of §2.1 generalized over $F$), so
$\mathrm{coeff}_0=\pm\prod\mathrm{roots}=\pm\alpha^d\eta^s$
(`Polynomial.Splits.coeff_zero_eq_prod_roots_of_monic`,
`Algebra/Polynomial/Splits.lean:416`) lies in $F$; hence $\alpha^d\in F$.
Conversely $\alpha^t\in F\Rightarrow\mathrm{minpoly}\mid X^t-\alpha^t$
(degree bound as in `KummerExtension.lean:545-553`) $\Rightarrow d\le t$.
The identification $\alpha^t\in F\iff a^t\in(F^\times)^N$ uses
$\eta\in F$: $x^N=a^t=(\alpha^t)^N\Rightarrow x/\alpha^t\in\mu_N\subseteq F$.

### 4.4 Two generators: prime-power decomposition + pairing (G5, est. 200–300 lines)

Following Phase 43 §3.2: with $N=2l$, $a_1=4^{l/m}$, $a_2=k^{l/n}$,
$K_{m,n}=F(a_1^{1/N},a_2^{1/N})$ (in our concrete packaging
$a_1^{1/N}=\alpha_C$ up to $\mu_N\subseteq F$). For each prime power
$q^s\Vert N$ let $K^{(q)}=F(\alpha^{N/q^s},\beta^{N/q^s})\subseteq K_{m,n}$.
Bézout ($\gcd_q(N/q^s)=1$) gives $\bigsqcup_q K^{(q)}=K_{m,n}$;
$[K^{(q)}:F]$ is a $q$-power (D1 twice: orders divide $q^s$), hence pairwise
coprime degrees give linear disjointness iteratively
(`IntermediateField.LinearDisjoint.of_finrank_coprime`,
`FieldTheory/LinearDisjoint.lean:607`, and
`IntermediateField.LinearDisjoint.finrank_sup`, `:411`:
$\mathrm{finrank}\sup=\prod\mathrm{finrank}$), so
$[K_{m,n}:F]=\prod_q d_q$.

$d_q$ as a subgroup order: $K^{(q)}/F$ is Galois (Normal by the §2.1
pattern over $F$: generators' minpolys divide $X^{q^s}-a_i$, roots
$\alpha_i\mu_{q^s}\subseteq K^{(q)}$). The map
$\sigma\mapsto(\sigma\alpha_1/\alpha_1,\sigma\alpha_2/\alpha_2)
\in\mu_{q^s}^2$ is injective (generators), with image the annihilator of
$\langle[a_1],[a_2]\rangle\subseteq F^\times/(F^\times)^{q^s}$ under the
Kummer pairing; since $\mu_{q^s}$ is cyclic, counting gives
$|\mathrm{Gal}|=|\langle[a_1],[a_2]\rangle|=d_q$ (using
`IsGalois.card_aut_eq_finrank`). The single-generator templates are
`autEquivRootsOfUnity`/`autEquivZmod` above; the two-generator counting is
the new content. *Risk note:* the alternative — iterated D1 orders with the
second order taken over $F(\alpha_1)$ — requires deciding
$q^s$-power membership in $F(\alpha_1)$, which via norms/Galois conjugates
amounts to the same pairing argument in disguise. Recommendation: formalize
the pairing only for the cases needed: $q^s=q$ odd prime (squarefree $l$)
and $q^s\in\{2,4\}$ (§4.6), where $\mu_{q^s}$ is $\mathbb Z/q$ or $\mu_4$
and the counting is elementary. Scope restriction to squarefree $m,n$ is
sufficient downstream ($\mu(m)\mu(n)=0$ off squarefree pairs).

### 4.5 Odd injectivity (G6, est. 120–200 lines)

**Lemma D3.** $q$ odd prime, $a\in\mathbb Q^\times$: if $a$ is a $q$-th
power in $F=\mathbb Q(\zeta_N)$ (any $N$), then it is a $q$-th power in
$\mathbb Q$. (Phase 43 §3.3.)

Proof via ramification (Phase 43's argument, formalizable with current
Mathlib): else pick a rational prime $r$ with $q\nmid v_r(a)$ (valuations
via `padicValRat`, `NumberTheory/Padics/PadicVal/Basic.lean:126`, and
`padicValRat.pow`). Let $E=\mathbb Q\langle x\rangle\subseteq F$, $x^q=a$,
$\mathfrak p\mid r$ in $E$ (`exists_maximal_ideal_liesOver_of_isIntegral`).
$q\cdot v_{\mathfrak p}(x)=v_{\mathfrak p}(a)=e_{\mathfrak p/r}v_r(a)$
(multiplicities in the Dedekind domain $\mathcal O E$;
`IsDedekindDomain.ramificationIdx_eq_multiplicity`, §3.5) with
$\gcd(q,v_r(a))=1$ gives $q\mid e_{\mathfrak p/r}\le[E:\mathbb Q]\le q$
($e\le$ finrank from $\sum ef=[E:\mathbb Q]$ in the Galois case, or
`Ideal.ramificationIdx_below_dvd` + degree bounds). Hence $[E:\mathbb Q]=q$.
$E/\mathbb Q$ is Galois: $F/\mathbb Q$ is abelian Galois
(`IsCyclotomicExtension.isAbelianGalois`, `Cyclotomic/Basic.lean:593`), the
fixing subgroup of $E$ is normal (abelian), and
`InfiniteGalois.normal_iff_isGalois` (`FieldTheory/Galois/Infinite.lean:257`)
gives `IsGalois ℚ E`. So $\zeta_qx\in E$, $\zeta_q\in E$, and
$q-1=[\mathbb Q(\zeta_q):\mathbb Q]\mid[E:\mathbb Q]=q$ — impossible.
Then $d_q=q^{\dim_{\mathbb F_q}\mathrm{span}\{[a_1],[a_2]\}}$ computed over
$\mathbb Q$ by valuations at $2$ and at an odd prime divisor of $k$
(Phase 43 §3.3: $r=3$ for $k\in\{36,18,6,-30\}$, $r=5$ for $k=10$), giving
$\prod_{q\ \mathrm{odd}}d_q=l_{\mathrm{odd}}\cdot\gcd(m,n)_{\mathrm{odd}}$.

### 4.6 The 2-part: quadratic-subfield tests for a finite list (G7, est. 200–300 lines)

Squarefree case: $s_2=v_2(2l)\in\{1,2\}$. Needed tests (Phase 43 §3.4):
$a\in\mathbb Q^\times$ (a product $4^{\alpha e_1}k^{\beta e_2}$ and its
square roots $c$, all with prime factors $\subseteq\{2,3,5\}$ and sign $\pm$)
is a square / 4th power in $F$. Reduction (Phase 43): $a=c^2$ in
$\mathbb Q$ $\Rightarrow$ ($a$ a 4th power in $F$ $\iff$ $c$ or $-c$ a square
in $F$), since $x^4=c^2\Rightarrow x^2=\pm c$. So everything reduces to:

**Lemma D4 (finite list).** For squarefree $d$ in
$\pm\{1,2,3,5,6,10,15,30\}$ and $N=2l$ with $v_2(N)\le2$:
$(\exists x\in F,\ x^2=d)\iff |\mathrm{disc}\mathbb Q(\sqrt d)|\mid N$,
where $\mathrm{disc}=d$ if $d\equiv1\ (4)$, else $4d$.

- *Sufficiency* is explicit and elementary: $i=\zeta_4$;
  $\sqrt{-3}=\zeta_3-\zeta_3^{-1}$ (square $=-1-2=-3$);
  $\sqrt3=\zeta_{12}+\zeta_{12}^{-1}$ (square $=1+2=3$ using
  $\zeta_{12}^2+\zeta_{12}^{-2}=1$);
  $\sqrt5=2s+1$ with $s=\zeta_5+\zeta_5^4$, $s^2+s-1=0$ from
  $1+\zeta_5+\zeta_5^2+\zeta_5^3+\zeta_5^4=0$;
  $\sqrt{\pm15}=\sqrt{\pm3}\cdot\sqrt5$ composita. Each prime-power piece
  lies in $F$ when the relevant $p^s\mid N$ (subfields
  $\mathbb Q\langle\zeta_{p^s}\rangle\subseteq F$ via
  `IsCyclotomicExtension.le_of_dvd`, `Cyclotomic/Basic.lean:912/954`).
  Cases with $8\mid\mathrm{disc}$ never satisfy $|\mathrm{disc}|\mid N$
  since $v_2(N)\le2$ — vacuous.
- *Necessity, odd primes:* $p\mid\mathrm{disc}(\sqrt d)$ odd
  $\Rightarrow$ $p$ ramifies in $\mathbb Q\langle\sqrt d\rangle$
  (contrapositive of `not_dvd_discr_iff_forall_mem`) $\Rightarrow$
  $p\mid\mathrm{disc}(F)$ (`NumberField.discr_dvd_discr`,
  `NumberTheory/NumberField/Discriminant/Different.lean:118`, tower
  $e$-divisibility) $\Rightarrow$ $p\mid N$
  (`IsCyclotomicExtension.Rat.natAbs_discr`, `NumberField/Cyclotomic/Basic.lean:720`:
  $\mathrm{disc}$'s prime support divides $N$).
- *Necessity, 2-part, $v_2(N)=1$ folds to odd:* $N=2m$, $m$ odd:
  $\mathbb Q(\zeta_{2m})=\mathbb Q(\zeta_m)$ (with $\zeta$ primitive $2m$-th,
  $\zeta_m=\zeta^2$ primitive $m$-th, $\zeta^{m+1}{}^2=\zeta_m$ and
  $\zeta^m=-1$ — order computation via `orderOf_pow'`,
  `GroupTheory/OrderOfElement.lean:400` — so $\zeta=-\zeta^{m+1}
  \in\mathbb Q(\zeta_m)$; field equality by the singleton criterion).
  Then $2$ is unramified in $F$ (§3.2 with modulus $m$) but ramifies in
  $\mathbb Q(\sqrt d)$ whenever $d\not\equiv1\ (4)$: contradiction.
- *Necessity, 2-part, $v_2(N)=2$, $d$ even:* the hard case. $F=\mathbb Q(i,\zeta_m)$
  ($m$ odd) is a compositum of linearly disjoint Galois extensions
  (disjointness: intersection $=\mathbb Q(\zeta_{\gcd(4,m)})=\mathbb Q$;
  coprime-discr linear disjointness is available:
  `NumberField.linearDisjoint_of_isGalois_isCoprime_discr`, `Different.lean:131`,
  using `natAbs_discr` coprimality for coprime moduli). If $\sqrt d\in F$,
  $d=2d'$: the Galois group is the product, and $\sqrt d=\sqrt2\sqrt{d'}$
  with $\sqrt{d'}$ controlled by the odd-prime/2-unramified arguments in
  $\mathbb Q(\zeta_m)$ and $\sqrt2\notin\mathbb Q(i,\zeta_m)$ because the
  unique quadratic subfield of the $2$-part $\mathbb Q(i)$ is $\mathbb Q(i)$
  itself while the character of $\sqrt2$ has conductor $8\nmid 4m$.
  Formalizing this character-free disjointness argument is the single
  hardest sublemma in §4; budget accordingly. (A shortcut: only the
  *specific* discriminants $24,40,-24,-120$ arise with $v_2\ge3$; in each
  case $|\mathrm{disc}|\nmid N$ is needed only as "$\sqrt d\notin F$ when
  $v_2(N)=2$", which the disjointness argument gives uniformly for even $d$.)

### 4.7 Assembly and scope

With D3/D4, $d_q,d_2$ are decided by divisibility/valuation conditions in
$\mathbb Q$; the Phase 43 Table 3.2 case analysis on
$(v_2(m),v_2(n),3\mid l_{\mathrm{odd}},5\mid l_{\mathrm{odd}})$ is then
finite arithmetic (`omega`/`decide` after packaging D4 as predicates on
$(s_2,3\mid l,5\mid l)$), yielding
$[K_{m,n}:\mathbb Q]=\varphi(2l)\cdot l_{\mathrm{odd}}\cdot\gcd(m,n)_{\mathrm{odd}}
\cdot d_2$ for squarefree $m,n$ and the five values of $k$.
**Scope warnings:** (i) the formula is proved (Phase 43) only for those five
$k$ — the $d_2$ table and the choice of auxiliary prime $r$ depend on
$k$'s factorization; (ii) non-squarefree $(m,n)$ would need $v_q>1$ Kummer
degrees and is *not* needed downstream ($\mu(m)\mu(n)=0$); (iii) $k=0$ is
excluded throughout (the field, and Phase 43's Lemma 3.1, degenerate).

---

## 5. Integration with Phase 43/45 machinery

1. Instantiate Phase 45 (`ProofGen/Erdos479/Phase45Isolation.lean`):
   `tendsto_split_density` needs `[Field K] [NumberField K] [IsGalois ℚ K]`
   and `PrimeIdealTheoremHyp K` (unchanged hypothesis — PIT is *not*
   discharged here). With $K:=$↥(KMN m n k), §1–§2 supply both instances.
   Output: $\#\{p\le X: \mathrm{splitCompletely}\}/ \pi(X)\to
   1/\mathrm{finrank}_{\mathbb Q}K_{m,n}$.
2. §3 gives $\{p:\mathrm{splitCompletely}\}\ \triangle\
   \{p:\mathrm{Level}_{m,n,k}(p)\}\subseteq\mathrm{Exc}$, a finite set
   (divide $2lk\cdot\mathrm{discr}\cdot\mathrm{Norm}(d_\alpha)\mathrm{Norm}(d_\beta)$).
   Hence the two counting functions differ by $O(1)$ and have the same
   density; `levelCountFour` is the $\le X$ count of the level predicate
   over odd primes (§3.1 bridge), so
   $\mathrm{levelCountFour}(k,X,m,n)/\pi(X)\to1/[K_{m,n}:\mathbb Q]$.
   Glue: one Finset symmetric-difference bound (~40 lines).
3. §4 identifies $1/[K_{m,n}:\mathbb Q]=c_{m,n}$ of Phase 43 §3.5, feeding
   the inclusion–exclusion of Phase 43 §2/§4 (already formalized in
   `ProofGen/Erdos479/Phase43Split.lean`) to get `FinPassHypFour`-shape
   densities. PIT for $K_{m,n}$ remains the analytic hypothesis, exactly
   as in Phase 45 — this audit changes nothing there.

**Recommended Phase 47 file** (`ProofGen/Erdos479/Phase47KMN.lean`), in order:
(1) §1.1 defs + power/integrality lemmas + `numberField_KMN` + internal
tower packaging; (2) §2.1 (S1) over general $F$ + (S2) + `isGalois_KMN`;
(3) §3.2 glue lemma + §3.4 criterion (from scratch) + Lemma R (§3.5) +
Lemma C1 (§3.6) + assembly theorem; (4) optionally §4 (D1 first — it is
independent and reusable).

## 6. Gaps itemized (effort = Lean lines, judgment)

| # | Gap | Route in Mathlib | Est. | Risk |
|---|---|---|---|---|
| G1 | Relative Kummer–Dedekind $f$/$e$ formulas + Lemma R | Adapt `NumberField/Ideal/KummerDedekind.lean:194-312` templates over $R=\mathcal O F$ | 250–400 | Medium (template exists; double-quotient equiv to relativize) |
| G2 | Conductor denominator finiteness (Lemma C1) | `Module.Finite` generators + `IsFractionRing` denominators; no existing lemma | 50–80 | Low–medium |
| G3 | $\kappa\cong\mathbb Z/p$ glue; primitive root in $\mathbb Z/p$ | `inertiaDeg_eq_of_isMaximal`, `finrank_eq_one_iff_bijective_algebraMap` (§3.5(iii)) | 80–150 | Low |
| G4 | Single-generator order formula D1 | `adjoin.finrank` + `Splits.coeff_zero_eq_prod_roots_of_monic` | 120–180 | Low–medium |
| G5 | Two-generator degrees $d_q$ (pairing + disjointness) | `LinearDisjoint.of_finrank_coprime`/`finrank_sup`; pairing via `autEquivRootsOfUnity` pattern | 200–300 | Medium–high |
| G6 | Odd injectivity D3 | Ramification in $\mathcal O E$ (`ramificationIdx_eq_multiplicity`) + abelian Galois subextension | 120–200 | Medium |
| G7 | Quadratic tests D4 (finite list) | Explicit Gauss-sum identities; ramification/discr for necessity; $v_2=2$ even case hardest | 200–300 | Medium–high |
| G8 | $\mathbb Q$-side criteria + Table 3.2 assembly | `padicValRat`, `Int.factorization`; finite case bash | 150–250 | Low |

Totals: construction+Galois assembly ≈150 lines over the scratch-verified
core; (iii) ≈450–700 lines (1 phase); (iv) closed form ≈900–1400 lines
(1–2 phases, independent of (iii)).

---

## Appendix A. Scratch verification record

Scratch file (temp, not part of the deliverable):
`C:\Users\davea\AppData\Local\Temp\opencode\phase46scratch\Scratch46.lean`,
imports `ProofGen.Erdos479.Phase45Isolation`,
`Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal`,
`Mathlib.FieldTheory.KummerExtension`, `Mathlib.RingTheory.RootsOfUnity.Complex`.
Command: `lake env lean <that file>` from the repo root → **exit code 0**,
warnings only (style-linter `haveI` suggestions on Prop goals, one unused
hypothesis name). Verified by compilation:

- uniform root lemma $(\exp(\log a/N))^N=a$; positive-real variant for $4$;
- `zetaC_prim`, `alphaC_pow`, `betaC_pow`;
- `IsIntegral ℚ` of all three generators;
- `numberField_KMN` via `finiteDimensional_adjoin` + `of_module_finite`
  (incl. automatic `Finite {ζ,α,β}` instance);
- `isGalois_of_splits` (generic Normal criterion) and
  `splits_minpoly_radical` (generic radical-generator splitting);
- `IsCyclotomicExtension {2l} ℚ ↥(adjoin ℚ {zetaC l})` + finrank $=\varphi(2l)$;
- **failure** of `Algebra ↥E ↥E'` synthesis for $E\le E'$ in $\mathbb C$
  (and success of `(IntermediateField.inclusion h).toAlgebra`);
- TowerTests: for abstract `(F : IntermediateField ℚ K)`, `[NumberField K]`:
  `Algebra F K`, `FiniteDimensional ℚ F`, `FiniteDimensional F K`,
  `Algebra (𝓞 F) (𝓞 K)`, `IsScalarTower ℤ (𝓞 F) (𝓞 K)`,
  `Module.Flat (𝓞 F) (𝓞 K)`, `Module.Finite (𝓞 F) (𝓞 K)`,
  `Algebra.IsIntegral (𝓞 F) (𝓞 K)`, and both `LiesOver` directions — all
  by `inferInstance`;
- `CyclotomicField`: `NumberField` by `inferInstance`; `IsCyclotomicExtension`
  **not** by `inferInstance` (explicit term =
  `CyclotomicField.isCyclotomicExtension (2*l) ℚ` works after
  `NeZero (2*l)` + `NeZero ((2*l : ℕ) : ℚ)` `haveI`s); `Rat.finrank`,
  `exists_isPrimitiveRoot`, `Rat.inertiaDeg_eq_of_not_dvd` all apply;
- `orderOf (p : ZMod N) = 1 ↔ N ∣ p - 1` (prime $p$, $p\nmid N$);
- `exists_pow_zmod_iff`: $(\exists x:\mathbb Z/p,\ x^N=a)\iff a^{(p-1)/N}=1$.

Also #check-verified signatures (recorded in scratch run logs): the full
name inventory of Appendix B, including `Ideal.inertiaDeg_tower`,
`Ideal.ramificationIdx_tower` (with its `[Module.Flat S T]` hypothesis),
`KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk`,
`NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply`,
`Field.exists_primitive_element`, `Module.finrank_mul_finrank`,
`orderOf_eq_one_iff`, `IntermediateField.minpoly_eq`,
`IntermediateField.adjoin.finrank`.

## Appendix B. Mathlib name index (exact names used above)

| Name | Location | Use |
|---|---|---|
| `NumberField.of_module_finite`, `.of_intermediateField` | NumberField/Basic.lean:65/72 | (i); latter inapplicable in $\mathbb C$ |
| `IntermediateField.finiteDimensional_adjoin` | IntermediateField/Adjoin/Basic.lean:617 | (i) |
| `Complex.isPrimitiveRoot_exp` | RingTheory/RootsOfUnity/Complex.lean:92 | $\zeta_C$ |
| `Complex.exp_log`, `.exp_nat_mul`, `.ofReal_exp`, `.ofReal_log` | Analysis/SpecialFunctions/Complex/Log.lean:41/71 + exp_nat_mul | roots |
| `IsPrimitiveRoot.isIntegral`, `.pow`, `.eq_pow_of_pow_eq_one`, `.map_of_injective` | RootsOfUnity/Minpoly, PrimitiveRoots.lean:263/572 | integrality, $\eta=\zeta^{l/m}$ |
| `IntermediateField.splits_of_mem_adjoin` | FieldTheory/Normal/Basic.lean:120 | (ii) |
| `normal_iff`, `isGalois_iff` | Normal/Defs.lean:45, Galois/Basic.lean:60 | (ii) |
| `IntermediateField.minpoly_eq` | FieldTheory/IntermediateField (Basic) | (ii) transport |
| `IsGalois.of_separable_splitting_field` | Galois/Basic.lean:559 | (ii) alternative |
| `IntermediateField.adjoin_rootSet_isSplittingField`, `.isSplittingField_iff`, `.splits_of_splits` | SplittingField/IsSplittingField.lean:194/185/159 | (ii) alternative |
| `Polynomial.IsSplittingField.mul`, `.finiteDimensional` | IsSplittingField.lean:94/126 | (ii)/(c) |
| `Polynomial.separable_X_pow_sub_C`, `Polynomial.Separable.mul` | FieldTheory/Separable.lean:411/186 | separability |
| `CyclotomicField`, `CyclotomicField.isCyclotomicExtension` | NumberTheory/Cyclotomic/Basic.lean:652/672 | route (b) |
| `IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin` | Cyclotomic/Basic.lean:939 | (i) $F$ in $\mathbb C$/$K_{m,n}$ |
| `IsCyclotomicExtension.isAbelianGalois`, `.isGalois`, `.le_of_dvd` | Cyclotomic/Basic.lean:593/595/912 | (iv) |
| `IsCyclotomicExtension.Rat.finrank` | NumberField/Cyclotomic/Basic.lean:46 | $\varphi(2l)$ |
| `IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd`, `.ramificationIdx_eq_of_not_dvd`, `.inertiaDeg_eq`, `.ramificationIdxIn_eq`, `.natAbs_discr`, `.discr` | NumberField/Cyclotomic/Ideal.lean:293/309/409/405; Basic.lean:720/659 | (iii)/(iv) |
| `IsCyclotomicExtension.finrank` (+ `Polynomial.cyclotomic.irreducible_rat`) | Cyclotomic/PrimitiveRoots.lean:177 | (iv) general base |
| `Ideal.inertiaDeg_tower`, `.ramificationIdx_tower`, `.inertiaDeg_eq_of_isMaximal`, `.ramificationIdx_eq_multiplicity` | RingTheory/RamificationInertia/Inertia.lean:130/121; Ramification.lean:287/240 | (iii) tower |
| `Ideal.inertiaDegIn_mul_inertiaDegIn`, `.ramificationIdxIn_mul_ramificationIdxIn`, `.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn` | NumberTheory/RamificationInertia/Galois.lean:191/200/221 | (iii) fallback |
| `KummerDedekind.quotMapEquivQuotQuotMap`, `.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk`, `.emultiplicity_factors_map_eq_emultiplicity` | NumberTheory/KummerDedekind.lean:78/104/120 | (iii) Lemma R |
| `NumberField.Ideal.primesOverSpanEquivMonicFactorsMod`, `.inertiaDeg_..._apply`, `.ramificationIdx_..._apply`; `NumberField.RingOfIntegers.exponent` | NumberField/Ideal/KummerDedekind.lean:194/294/305/66 | (iii) template |
| `X_pow_sub_C_eq_prod`, `X_pow_sub_C_splits_of_isPrimitiveRoot`, `irreducible_X_pow_sub_C_iff_forall_prime_of_odd`, `irreducible_X_pow_sub_C_of_prime_pow_of_ne_two`, `finrank_of_isSplittingField_X_pow_sub_C`, `isGalois_of_isSplittingField_X_pow_sub_C`, `IntermediateField.adjoin_root_eq_top_of_isSplittingField`, `autEquivRootsOfUnity`, `autEquivZmod`, `isCyclic_tfae` | FieldTheory/KummerExtension.lean:86/67/139/157/480/476/391/417/450/582 | (iv) single-gen inventory |
| `Polynomial.Splits.coeff_zero_eq_prod_roots_of_monic`, `Polynomial.Splits.of_dvd` | Algebra/Polynomial/Splits.lean:416 | (iv) D1, (iii) |
| `IntermediateField.adjoin.finrank` | FieldTheory/IntermediateField | (iv) D1 |
| `IntermediateField.LinearDisjoint.finrank_sup`, `.of_finrank_coprime` | FieldTheory/LinearDisjoint.lean:411/607 | (iv) D2 |
| `NumberField.discr_dvd_discr`, `.linearDisjoint_of_isGalois_isCoprime_discr`, `.not_dvd_discr_iff_forall_mem` | NumberField/Discriminant/Different.lean:118/131/200 | (iv) D4, (iii) $e$ |
| `Algebra.finrank_eq_one_iff_bijective_algebraMap` | LinearAlgebra/Dimension/FreeAndStrongRankCondition.lean:291 | (iii) $\kappa\cong\mathbb Z/p$ |
| `finrank_quotient_span_eq_natDegree` | RingTheory/AdjoinRoot.lean:831 | (iii) $f$-formula template |
| `FiniteField.unit_isSquare_iff`, `.pow_card_sub_one_eq_one` | FieldTheory/Finite/Basic.lean:819 | (iii) §3.4 |
| `orderOf_pow'`, `orderOf_pow_orderOf_div`, `orderOf_eq_one_iff` | GroupTheory/OrderOfElement.lean:400/409 | (iii)/(iv) |
| `exists_maximal_ideal_liesOver_of_isIntegral` | RingTheory/Ideal/GoingUp.lean:370 | (iii) existence of $\mathfrak p$ |
| `IsAlgClosed.splits`, `.exists_pow_nat_eq`, `.lift` | FieldTheory/IsAlgClosed/Basic.lean:63/81/365 | roots, route (b) |
| `Field.exists_primitive_element` | FieldTheory/PrimitiveElement.lean:208 | §3.5 alternative (not recommended) |
| `padicValRat` | NumberTheory/Padics/PadicVal/Basic.lean:126 | (iv) D3/D4 |
| `InfiniteGalois.normal_iff_isGalois` | FieldTheory/Galois/Infinite.lean:257 | (iv) D3 |

## Appendix C. Negative results (grep absences, this checkout, Mathlib v4.36.0)

- `IsKummerExtension` (class): **absent** — no multi-generator Kummer theory.
- `Frobenius` in `FieldTheory/KummerExtension.lean`: **absent**; no
  Frobenius-splitting criterion for radical extensions anywhere (the
  Hilbert-theory files give group-order characterizations only, §3.7).
- `conductor ≠ ⊥` / conductor-nonzero lemma: **absent** (needed for G2).
- `IntermediateField.isGalois_adjoin_of_isSplittingField` (guessed name):
  **absent**; correct interface is `IsGalois.of_separable_splitting_field`
  with an `IsSplittingField` instance (§2.2).
- Even-$n$ / $p=2$ Kummer irreducibility criteria: **explicit TODOs** in
  `KummerExtension.lean:48,118,156`.
- `Algebra ↥E ↥E'` for `E ≤ E'` in $\mathbb C$: **not synthesized**
  (scratch-proved failure; use internal packaging or `inclusion.toAlgebra`).
- `IsCyclotomicExtension {2*l} ℚ (CyclotomicField (2*l) ℚ)` by
  `inferInstance`: **fails** even with `NeZero` `haveI`s; supply
  `CyclotomicField.isCyclotomicExtension (2*l) ℚ` explicitly (scratch).
- Chebotarev / Frobenius density / prime ideal theorem for general $K$:
  absent (unchanged from Phase 43 §6.4; PIT remains a hypothesis, §5).
