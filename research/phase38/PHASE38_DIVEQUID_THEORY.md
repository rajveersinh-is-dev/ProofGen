# Phase 38 (S2) — Divisor-Equidistribution Theory for Erdős Problem 479

**Status.** Research theory note only. No Lean files were edited. Nothing
here proves Erdős 479, HT-AD, DivEquidHyp, or infinitude of `A(k)` for any
`k`. Claims are tagged **[PROVED]** (elementary proof given here, or a
conditional implication whose hypotheses are named), **[HEURISTIC]**
(random-model estimate), **[COMPUTED]** (script output, protocol in §8), or
**[OPEN]**. Erdős 479 remains **OPEN**.

**Scope.** Even `k` throughout (the base-4 composite route), `k` fixed.
Notation is Phases 15/36/37's: `P_k` for admissible primes,
`d_p=ord_p(4)`, `φ_p=φ(d_p)`, `a_p` the unique residue in `[0,d_p)` with
`4^{a_p}≡k (mod p)` (so `gcd(a_p,d_p)=1`), `N_p=4^p-k`. New symbols for this
note are defined in §1: `Q'_p`, `ω'_p`, `ν^{all}_p`, `m_p` (the divisor main
term, Lean name `divMainFour` in §5).

## 0. Verdict

> **DivEquidHyp is plausible via the CLT heuristic; no provable route is
> known. Its analytic content is of HT-AD strength for divisor sums
> (same varying-modulus wall; not a proved logical equivalence with
> HT-AD, §4.5), and even if true it yields no element of `A(k)`.**

In detail:

(i) **[PROVED, §2]** The exact character formula, including the `q∣d_p`
exclusion, is
`ν^{all}_p = 2^{ω'_p}/φ_p + (1/φ_p) Σ_{χ≠1} χ(a_p^{-1}) ∏_{q∣N_p, q∤d_p}(1+χ(q))`.
Divisors sharing a factor with `d_p` contribute factor `1+χ(q)=1` for every
`χ` and can never lie in the unit class `a_p`; the main term counts exactly
the `2^{ω'_p}` squarefree divisors coprime to `d_p`.

(ii) **[PROVED identity + HEURISTIC evaluation, §3]** Parseval gives
`Σ_{χ≠1}|∏(1+χ(q))|² = φ_p·N_=(p) − 2^{2ω'_p}`, where
`N_=(p)=#{(M,M'):M≡M' (mod d_p)}` over coprime squarefree divisors.
The diagonal `M=M'` contributes `2^{ω'_p}` to `N_=`; with off-diagonal
uniformity, `Σ_{χ≠1}|P_χ|²≈(φ_p−1)2^{ω'_p}` and the `a`-averaged RMS error
satisfies `RMS²≈m_p=2^{ω'_p}/φ_p`, **not** `m_p+m_p²`: the `m_p²` term is
the principal character, which the error excludes by definition (§3.3
resolves the `m(1+φ/2^{ω'})` expression in the brief).

(iii) **[HEURISTIC, §4]** If the per-`p` errors were uncorrelated across
`p`, `(Σ_{p≤X}E_p)²` would be dominated by `Σ_p m_p`, giving fluctuation
`√(Σm_p)=o(Σm_p)` as soon as `Σm_p→∞` — under the brief's stipulated
scale `Σm_p~(log X)³` this is `(log X)^{3/2}=o((log X)³)`. **Scale
correction:** `Σm_p~(log X)³` is not the correct scale (§4.2, already
flagged in Phase 36 §3.1): `ω'_p` has normal order `~log p`, so
`2^{ω'_p}` is polynomial in `p`, and both heuristic models (typical-value
and Poisson-mean) give `Σm_p` polynomially large, hence an even smaller
relative fluctuation `~(Σm_p)^{-1/2}`. The `o(·)` conclusion is robust to
the correction; the `(log X)³` scale is not. Cross-`p` uncorrelatedness is
the whole content: no known theorem (large sieve, Bombieri–Vinogradov,
GRH for Dirichlet characters, finite Chebotarev, sieve moments) bounds
`Σ_{p≤X}E_p` for this varying-modulus divisor product (§4.5).

(iv) **[PROVED conditional implication + COMPUTED counterexamples, §6–7]**
DivEquidHyp plus the divergence inputs (`ω'_p≥1` eventually and
`Σ_{p∈P_k}1/p→∞`, both OPEN for target `k`; abc would give the first,
Phase 19/20) implies `ν^{all}_p>0` infinitely often. It does **not** imply
any element of `A(k)`: in-class squarefree hits are typically `M=1`, even
`M`, or non-sharp composite `M`, none of which satisfies the Phase 10
criterion. The expected sharp-composite count is `~C_k·S(X)~C_k·loglog X`
(Phase 36/37, with `C_k^{(600)}=0` computed) against a divisor main term
that is polynomially large (or `(log X)³` even on the brief's scale), so
the sharp fraction tends to `0`; supply needs sharp-restricted
equidistribution (§7.4), which is HT-AD-strength Phase 36/37 (M1).

## 1. Notation and exact definitions

Fix even `k≠0`. For prime `p>2`, `p∤k`, with `ord_p(k)=ord_p(4)` (i.e.
`p∈P_k`, Lean `admissibleFourPrimes`; `admLeFour k X` is the finset of such
`p≤X`, `Phase15HDBridge.lean:44-45`):

```
d_p = ord_p(4) ≥ 1,   φ_p = φ(d_p),   N_p = 4^p - k   (≠0 for all but
                                                      finitely many p;
                                                      §1.2 edge cases),
a_p ∈ [0,d_p), 4^{a_p} ≡ k (mod p), gcd(a_p,d_p)=1.
```

Let `𝒫_p` be the set of *distinct* prime divisors of `N_p` (of `|N_p|` in
Lean's `natAbs` convention). Define

```
Q'_p  = { q ∈ 𝒫_p : q ∤ d_p },     ω'_p = |Q'_p|,
𝒟_p   = { ∏_{q∈S} q : S ⊆ 𝒫_p }   (all positive squarefree divisors of N_p),
𝒟'_p  = { ∏_{q∈S} q : S ⊆ Q'_p }  (the squarefree divisors coprime to d_p),
ν^{all}_p = #{ M ∈ 𝒟_p : M ≡ a_p (mod d_p) },
m_p       = 2^{ω'_p} / φ_p          (summand of Lean divMainFour k X, §5),
E_p       = ν^{all}_p − m_p.
```

Three warnings against conflation with Phase 15 objects. (a) `ν^{all}_p`
includes `M=1` and even `M` (for even `k`, `2∣N_p`). (b) `Q'_p` includes
small primes `q≤p` (e.g. `q=3`); Phase 15's `bigPrimeDivsFour` imposes
`q>p`, which is the right filter for *prime* hits `ν_p` but would destroy
the divisor product: a squarefree divisor `M` is a product over *all* its
prime factors, small ones included. (c) The odd-only variant
`ν^{all,odd}_p` (restrict to odd `M`, main term `2^{ω'_{odd,p}}/φ_p` with
`Q'_{odd,p}=Q'_p∖{2}`) has the analogous exact formula with the product
over odd `q∤d_p` only (§2, Remark). Unless stated, `ν^{all}` is the
all-primes version of the brief.

### 1.1 The class condition in dual form

For `p∈P_k`, `M≡a_p (mod d_p) ⟺ p∣4^M−k` **[PROVED]** (Phase 36 §1.1:
`4^M≡4^{a_p}≡k`). For *fixed* `M` with `4^M≠k`, the hit condition therefore
holds for only the finitely many prime divisors `p` of the fixed integer
`4^M−k` — the structural reason fixed-`M` supply arguments cannot produce
infinitely many hits (§4.4, §7).

### 1.2 Edge cases

`d_p=1` (`φ_p=1`): there is one character, the formula of §2 reads
`ν^{all}_p=2^{ω'_p}`, `E_p=0` exactly; every `M` is `≡0≡a_p (mod 1)`.
`N_p=0` (`4^p=k`): `𝒟_p` in Lean (`Nat.divisors 0 = ∅`) is empty while
`m_p=1/φ_p≠0`, so §2 needs the hypothesis `N_p≠0`. For fixed `k` this
excludes at most one `p`; it cannot occur for large `p` since `|4^p−k|→∞`.

## 2. The exact character formula **[PROVED]**

**Theorem.** Let `p∈P_k`, `N_p≠0`, `d=d_p`, `φ=φ(d)`. Then, with `χ`
ranging over Dirichlet characters mod `d` (values in `ℂ`, `χ(x)=0` if
`gcd(x,d)>1`),

```
ν^{all}_p  =  (1/φ) Σ_χ χ(a_p^{-1}) ∏_{q∈𝒫_p} (1+χ(q))
           =  2^{ω'_p}/φ  +  (1/φ) Σ_{χ≠1} χ(a_p^{-1}) ∏_{q∈Q'_p} (1+χ(q)).
```

*Proof.* Four finite steps; no approximation anywhere.

1. *Orthogonality indicator.* For `M≥1`, `(1/φ)Σ_χ χ(a_p^{-1})χ(M)` equals
`1` if `M≡a_p (mod d)` and `0` otherwise. If `gcd(M,d)=1` this is character
orthogonality on `(ℤ/d)^×` (Mathlib:
`DirichletCharacter.sum_char_inv_mul_char_eq`, used identically at
`Phase15HDBridge.lean:207-213` and `Phase23HTAD.lean:51-52`). If
`gcd(M,d)>1` then `χ(M)=0` for every `χ`, the sum is `0`, and indeed
`M≢a_p` since `a_p` is a unit.

2. *Expansion over squarefree divisors.* Summing the indicator over
`M∈𝒟_p` and swapping finite sums,

```
ν^{all}_p = (1/φ) Σ_χ χ(a_p^{-1}) Σ_{M∈𝒟_p} χ(M).
```

3. *Product form.* `Σ_{M∈𝒟_p}χ(M) = ∏_{q∈𝒫_p}(1+χ(q))`: expand the product
over subsets `S⊆𝒫_p`; `∏_{q∈S}χ(q)=χ(∏_{q∈S}q)` by multiplicativity of
`χ` as a `MulChar` on `ℤ/d` (valid also for non-units), and
`S↦∏_{q∈S}q` is a bijection `𝒫(𝒫_p)→𝒟_p` (squarefree divisors ↔ sets of
distinct prime factors; exponents in `N_p` are irrelevant).

4. *The `q∣d_p` factors disappear.* If `q∣d_p` then `q` is a non-unit mod
`d`, so `χ(q)=0` for **every** `χ` (including the principal character
`χ_0`, which is `1` on units and `0` off units), and the factor is
`1+χ(q)=1`. Deleting these factors restricts the product to `Q'_p`. For
`χ_0` each remaining factor is `1+1=2`, giving `2^{ω'_p}`; dividing by `φ`
gives the main term `m_p`. Splitting off `χ=1` gives the stated formula.
∎

**Equivalent subset form.** Expanding the product back (`χ(M_S)` over
subsets) and using step 1 in reverse,

```
E_p = Σ_{M∈𝒟'_p} ( 1_{M≡a_p (mod d_p)} − 1/φ_p ),        (★)
```

which is often the most useful form: `𝒟'_p`, not `𝒟_p`, because the
`φ_p^{-1}` main-term share must be charged only to divisors that *could*
hit. (Summing `1_{M≡a_p}` over all of `𝒟_p` equals summing over `𝒟'_p`,
by step 1.)

**Corollary (divisors sharing factors with `d_p`).** Write uniquely
`M=M_c·M_d` with `M_c` composed of primes `q∤d_p` and `M_d` of primes
`q∣d_p` (disjoint prime sets, so `gcd(M_c,M_d)=1`). If `M_d>1` then
`gcd(M,d)>1`, so `M≡a_p` is impossible. Hence hits are exactly the
in-class elements of `𝒟'_p`, counted with main term `2^{ω'_p}/φ_p` — the
`q∣d_p` prime divisors inflate neither the hit count nor the main term.
This is the precise content of "plus `q∣d_p` factors handled separately"
in the brief: they are handled by *deletion*, with factor `1`.

**Corollary (subgroup obstruction).** Let `H_p=⟨q mod d_p:q∈Q'_p⟩≤(ℤ/d_p)^×`.
If `a_p∉H_p` then `ν^{all}_p=0` (every `M∈𝒟'_p` lies in `H_p`). More
generally, if `χ≠1` is trivial on `H_p` then `χ(q)=1` for all `q∈Q'_p`, so
`∏(1+χ(q))=2^{ω'_p}` and that character contributes its full main-term
size `m_p·χ(a_p^{-1})` to the error. **[PROVED]** (immediate from the
Theorem). This is the Phase 11/36 `H2` obstruction transported from prime
divisors to all squarefree divisors. Computed instance: `k=36,p=13`
(`d_p=6`, `H_p={1}`, index `2`, `a_p=5∉H_p`, `ν^{all}_p=0`, `m_p=2`,
`E_p=−2`) **[COMPUTED, §8]**.

**Remark (odd variant).** Restricting 𝒟′ to odd `M` deletes the factor
`(1+χ(2))` when `2∈Q'_p` (i.e. `k` even and `2∤d_p`) and replaces `m_p` by
`2^{ω'_{odd,p}}/φ_p`. The proof is identical. DivEquidHyp below is stated
for the brief's all-primes `ν^{all}`; the odd variant is a separate
hypothesis (its hits are the only ones that can feed Phase 10).

## 3. Parseval / second moment at fixed `p`

### 3.1 Exact identities **[PROVED]**

Write `ν_t=#{M∈𝒟'_p:M≡t}` for `t∈(ℤ/d)^×`, so `Σ_tν_t=2^{ω'_p}`,
`ν^{all}_p=ν_{a_p}`, and
`N_=(p):=Σ_tν_t²=#{ (M,M')∈𝒟'_p² : M≡M' (mod d_p)}`.
Let `P_χ=∏_{q∈Q'_p}(1+χ(q))=Σ_{M∈𝒟'_p}χ(M)`. Orthogonality over `χ`
applied to pairs `(M,M')` (both units, since `M,M'∈𝒟'_p`) gives

```
Σ_{all χ} |P_χ|²  =  φ_p · N_=(p),
Σ_{χ≠1}  |P_χ|²  =  φ_p · N_=(p) − 2^{2ω'_p}  =  φ_p · Σ_t (ν_t − m_p)².
```

The first line is the brief's "`Σ_χ|∏(1+χ(q))|²=φ·#{M≡M'}`" (over
coprime squarefree divisors). The second is Parseval over `t`. In
particular the **average over the target class** `a` (uniform on units) is
determined exactly:

```
RMS_a²  :=  (1/φ_p) Σ_t (ν_t−m_p)²  =  (1/φ_p²) Σ_{χ≠1}|P_χ|²
        =  N_=(p)/φ_p − 2^{2ω'_p}/φ_p².
```

This average is *not* `E_p²` for the actual `a_p`; §3.3 discusses the gap.

### 3.2 Heuristic evaluation **[HEURISTIC]**

Split `N_=` into diagonal (`M=M'`: exactly `2^{ω'_p}` pairs, no model
needed) and off-diagonal (`4^{ω'_p}−2^{ω'_p}` pairs). Modelling
off-diagonal residues as independent uniform units gives collision
probability `1/φ_p` per pair, i.e.

```
N_=(p)  ≈  2^{ω'_p} + (4^{ω'_p}−2^{ω'_p})/φ_p
       =  2^{2ω'_p}/φ_p + 2^{ω'_p}(1−1/φ_p).
```

(Including the diagonal in the uniform expectation `4^{ω'_p}/φ_p` would
miss the diagonal excess, which is precisely the variance term below.)
Hence

```
Σ_{χ≠1}|P_χ|²  ≈  (φ_p−1)·2^{ω'_p},     RMS_a² ≈ m_p·(1−1/φ_p),     RMS_a ≈ √m_p.
```

Characterwise this matches the random-residue model: for fixed `χ≠1` and
`q` uniform units, `E|1+χ(q)|²=2+Eχ(q)+Eχ̄(q)=2`, so
`E|P_χ|²=2^{ω'_p}` by independence over `q`, and summing over the `φ_p−1`
nontrivial characters gives the same `(φ_p−1)2^{ω'_p}`. **[COMPUTED]**
On the 23 complete-factorisation values of §8, `RMS_a²/m_p` has medians
`0.65–0.83` per `k` (range `0–2`), consistent with `RMS_a²≈m_p` at these
tiny sizes (the `0`s are small-`φ_p` cases of exact equidistribution).

### 3.3 Correction of the `m_p+m_p²` expression

The brief's intermediate `RMS²≈m_p·(1+φ_p/2^{ω'_p})=m_p+m_p²` comes from
`(1/φ_p²)Σ_{all χ}|P_χ|²≈m_p²+m_p`: the `m_p²` is the **principal**
character `|P_{χ_0}|²/φ_p²=2^{2ω'_p}/φ_p²`. The error `E_p` excludes
`χ_0` by definition (it is the main term), so the correct averaged
variance is `m_p(1−1/φ_p)`, and `Σ_p RMS²≈Σ_p m_p` (diagonal in `p`), with
no `Σ_p1=#{adm p}` term and no `Σ_p4^{ω'_p}/φ_p²` term. Those spurious
terms would matter only for the uncentred second moment
`E_a[ν_a²]=RMS_a²+m_p²`. (Even if retained, §4 shows they would not change
the `o(main)` conclusion under either scale — but the identity is wrong
as stated and should not be propagated.)

### 3.4 Why the average over `a` is only a heuristic for `a_p`

Two distinct obstructions, both invisible after averaging over `a`:

* *Subgroup concentration.* By Cauchy–Schwarz on the support
`H_p⊆(ℤ/d_p)^×`, `N_=(p)≥4^{ω'_p}/|H_p|`, so
`Σ_{χ≠1}|P_χ|²≥4^{ω'_p}(φ_p/|H_p|−1)+…` and
`RMS_a²≳m_p²·(φ_p/|H_p|−1)`. If `[H_p]` has index `>1` the RMS is of order
`m_p` (or larger), not `√m_p` (§2 Corollary; computed instance
`k=36,p=13`). The model needs `H_p=(ℤ/d_p)^×`, i.e. the `~log p` residues
`q mod d_p` must generate — plausible for random residues, unproved here,
and false for individual small `p`.
* *Deterministic target.* `a_p` is the discrete log of `k` base `4` mod
`p`, not a uniform unit independent of `{q mod d_p}`. **[HEURISTIC]**
treats it as generic; any systematic correlation (e.g. `a_p∉H_p` for a
positive `m_p`-weight of `p`) would give `E_p=−m_p` on that set and break
DivEquidHyp by a constant factor, while leaving all `a`-averages unchanged.

## 4. Summation over `p`: scale, CLT heuristic, and cross-`p` correlations

DivEquidHyp (precise Lean form in §5) is the **signed** statement

```
Σ_{p∈P_k, p≤X} E_p  =  o( M(X) ),     M(X):=Σ_{p∈P_k,p≤X} m_p.
```

Signedness is essential: heuristically `Σ|E_p|` is *not* `o(M(X))` (e.g.
if `ν^{all}_p∈{0,1}` with `m_p≪1`, then `E|E_p|≈2m_p`). This matches the
in-tree HT-AD shape (`Phase23HTAD.lean:306-307`: `νSum−Main=o(Main)`,
signed; the absolute `errSum` version is the strictly stronger sufficient
condition).

### 4.1 The brief's stipulated scale (conditional arithmetic)

If one *stipulates* `M(X)~(log X)³` (as in the task context), then under
the §3.2 variance model with uncorrelated errors,
`Var(ΣE_p)≈Σm_p=M(X)`, fluctuation `≈√M(X)~(log X)^{3/2}=o(M(X))` — the
CLT conclusion requested. Even the spurious `Σm_p²=Σ4^{ω'_p}/φ_p²` of
§3.3 would be `≪(log X)³` on that stipulation (with `φ_p≍p` in the dominant
sector, `Σ_{adm p}(log p)^c/p²` converges). So on the stipulated scale the
conclusion holds but for partly wrong reasons. The scale itself is wrong,
next.

### 4.2 Correct scale of `M(X)` **[HEURISTIC; model-sensitive]**

`ω'_p` is the number of distinct prime factors of `N_p=4^p−k` not dividing
`d_p`. Since `log|N_p|~p·log4`, the normal order is
`ω(N_p)~log log|N_p|~log p` — **not** `~loglog p`. (`loglog(4^p)=log p`;
confusing the two is the source of the `(log X)³` scale. Phase 36 §3.1
already records this correction: "`2^{ω_p}` is typically `p^{ln2}` …
polynomial in `p`, not polylogarithmic.") Two standard random models
disagree on the *mean* of `2^{ω'_p}`, so `M(X)` has no model-independent
heuristic asymptotic; both give `M(X)→∞` polynomially, far above
`(log X)³`:

* *Typical-value model.* Plug the normal order `ω'_p≈log p` into
`2^{ω'_p}`: `2^{ω'_p}≈p^{ln2}`. In the dominant sector `d_p=(p−1)/2`
(Phase 32, ~85% of admissible `p`), `φ_p≍p^{1−o(1)}`, so
`m_p^{typ}≈p^{ln2−1}·(log p)^{O(1)}→0` and, if `P_k` has positive density
`c_k` among primes (itself conjectural, §4.5),
`M(X)≈c_k∫^X x^{ln2−1}(log x)^{O(1)}dx/log x ≍ X^{ln2}/(log X)^{O(1)}`.
* *Poisson-mean model.* If `ω'_p~Poisson(μ_p)`, `μ_p~log p` (the
Phase 27/31 `μ_p`-model), then `E[2^{ω'_p}]=e^{μ_p}≈p`, so
`E[m_p]≍1` in the dominant sector and `M(X)≍X/log X` up to polyloglog
factors — dominated by large-deviation values `ω'_p≈2μ_p`. (Analogy:
`Σ_{n≤x}2^{ω(n)}~Cx log x` is tail-dominated; whether the sparse
exponential sequence `4^p−k` behaves like Poisson or like its median is
**[OPEN]** — the distribution of `ω(4^p−k)` over admissible `p` is not
established in-tree.)

Either way `√M(X)/M(X)=M(X)^{-1/2}→0` polynomially fast, stronger than
`(log X)^{-3/2}`. The CLT heuristic for DivEquidHyp is therefore *more*
plausible on the corrected scale, not less; what must be discarded is any
argument that quotes `(log X)³` as `M(X)`.

### 4.3 A model-independent lower bound (conditional inputs)

If `ω'_p≥1` then `m_p≥1/φ_p`. Hence (adapting the Phase 15/18/20 chain
`sumInvTotientFour_le_mainFour_add_prefix`,
`tendsto_sumInvTotientFour_of_tendsto_sumInvPrimeFour`):
eventual `ω'_p≥1` plus `Σ_{p∈P_k}1/p→∞` (which implies
`S(X)=Σ1/φ_p→∞` since `1/p≤1/φ_p`, `Phase20AbcBridge.lean:144-181`)
implies `M(X)→∞`. Both inputs are **[OPEN]** for target `k`: eventual
`ω'_p≥1` would follow from abc via the proved Phase 20 implication
`omegaFour_pos_eventually_of_abcConjecture` (`bigPrimeDivsFour⊆Q'_p`
gives `ω'_p≥ω_p≥1`); divergence of `Σ_{P_k}1/p` is an Artin/Chebotarev-type
density statement. Unconditionally, even `M(X)→∞` is not known — but no
`ω`-distribution model is needed for it beyond these two inputs.

### 4.4 Cross-`p` correlations: exact expansion and overlap lemma

```
(Σ_p E_p)² = Σ_p E_p² + 2 Σ_{p<p'} E_pE_{p'}.
```

Expanding `(★)` for `E_pE_{p'}` gives a double sum over
`M∈𝒟'_p, M'∈𝒟'_{p'}` of `(1_{M≡a_p}−1/φ_p)(1_{M'≡a_{p'}}−1/φ_{p'})`.
Grouping instead by fixed `(M,M')` (the dual view): `M∣N_p` forces (for
adm-composed `M`, CRT-compatible) `p≡α_M (mod e_M)`,
`e_M=lcm_{r∣M}e_r`, while the hit factor `1_{M≡a_p}` forces `p∣4^M−k`
(§1.1) — finitely many `p` per `M`. The `q`-side inner sums the brief
asks about are exactly this: sums over `p` in the AP `α_M mod e_M` of
`p`-dependent characters `χ_p` mod the varying `d_p`. There is no fixed
modulus.

**Overlap lemma [PROVED, elementary].** If distinct admissible `p,p'`
share a prime divisor `q` of both `N_p,N_{p'}`, then either `q` is
adm-type (`q∈P_k`, a property of `q` alone, forcing case (i) at every
occurrence) and `p≡p'≡α_q (mod e_q)`, so `e_q≤|p−p'|<X`; or `q` is not
adm-type, in which case every occurrence is case (ii) and `q` determines
that prime uniquely (`p=gcd(α_q,e_q)`), so it cannot divide both. (Phase 11
F7 / Phase 37 §2.1 dichotomy.) So `Q'_p∩Q'_{p'}` is contained in the sparse
small-`e_q` pool — heuristically `O(1)` shared primes, and most subset
pairs `(M,M')` are coprime. This supports the uncorrelatedness
**[HEURISTIC]** but does not prove covariance bounds: disjointness of
prime divisors does not decouple the residue conditions
`M≡a_p (mod d_p)`, `M'≡a_{p'} (mod d_{p'})` with `a_p,a_{p'}` linked to
`p,p'` through discrete logs, nor the subgroup obstructions of §3.4
(which are per-`p` biases, not fluctuations).

### 4.5 Is any known theorem applicable? No.

| Tool | Why it does not bound `Σ_p E_p` |
|---|---|
| Large sieve | Bounds `Σ_{d≤D}Σ_χ|Σ_n a_nχ(n)|²` for a *fixed* coefficient sequence `a_n`. Here the product `∏_{q∣N_p}(1+χ_p(q))` has modulus `d_p` tied to the summation index `p`, coefficients supported on divisors of `4^p−k` (depending on `p`), and `M` ranging to `4^X`. Grouping by `d=d_p` leaves `O(ω(Φ_d(4)))` values of `p` per `d` but the inner object is still a divisor sum over `4^p−k`, not `Σ a_nχ(n)` with `p`-independent `a_n`. |
| Bombieri–Vinogradov / Siegel–Walfisz | Equidistribution of *primes* in APs to fixed moduli `e≤X^{1/2−ε}` (resp. `(log X)^A`). Needed: `p∈P_k` (exact-order condition, not primes) in APs `mod e_M` with `e_M` up to `≫X` for typical subsets `M` (most `M∈𝒟'_p` contain a large prime `q` with `e_q~q`), plus the class condition. Even the `P_k`-in-AP input at fixed modulus is Artin-strength (§4.5 below). |
| GRH / Burgess for `L(s,χ)`, `χ mod d_p` | Controls linear sums `Σ_{n≤y}χ(n)`. `P_χ=Σ_{M∣N_p}χ(M)` is a short divisor-supported sum with `ℓ¹`-mass `2^{ω'_p}` over `M≤4^p`; GRH-type bounds (`≪√(4^p)·polylog`) are useless against a main term of size `2^{ω'_p}/φ_p`, and say nothing about `χ(a_p^{-1})` phases across varying `d_p`. |
| Finite Chebotarev | `P_k` is not a Chebotarev condition in any fixed finite extension: `ord_p(4)=ord_p(k)` depends on the full factorisation of `p−1` and discrete logs, i.e. on the infinite Kummer tower `ℚ(ζ_n,4^{1/n},k^{1/n})`. Hooley-type GRH arguments handle Artin densities for fixed conditions in such towers (truncated, modulus `(log X)^A`); no such result at the uniformity `e_M≤X^{1/2−ε}`, with joint class conditions and pair moments, is known or in-tree. |
| Turán–Kubilius / Erdős–Kac for `ω(4^p−k)` | Controls the *count* `ω'_p` (hence the scale of `m_p`, §4.2), not the residues `q mod d_p` or the phases `χ(a_p^{-1})`. Equidistribution of counts does not imply equidistribution of subset products. |
| Multiplicative-function averages along `4^p−k` | `P_χ` is a multiplicative function of `N_p` *twisted by a character whose modulus depends on `p`*. No fixed twist, no fixed modulus: the hypotheses of sieve/multiplicative averaging theorems fail at the first step. |

**Assessment.** DivEquidHyp has exactly the HT-AD shape — signed
`o(main)` cancellation of `χ(a_p^{-1})·(divisor character sum)` over
admissible `p` with varying modulus `d_p` — with `Σ_qχ(q)` (primes)
replaced by `∏_q(1+χ(q))` (divisors). The product form is a genuine
structural advantage over the sharp-restricted sum (§7.4), but it does
not lower the uniformity wall: neither HT-AD nor DivEquidHyp is known to
follow from the other by any formal manipulation (divisor equidistribution
with tolerance `o(M(X))`, `M` polynomially large, cannot recover prime
equidistribution with tolerance `o(log X)`, and prime equidistribution
does not control joint residues of several `q∣N_p`). "Equivalent-strength"
in the verdict means: same open analytic core, no known proof route at
lower strength.

## 5. DivEquidHyp in Lean-friendly form

As formalized in the parallel Phase 38 Lean file
(`ProofGen/Erdos479/Phase38DivEquid.lean:37-61`), mirroring
`Phase15HDBridge.lean:56-95` and `Phase23HTAD.lean:306-307`. Note the
naming convention: `divMainFour k X` is the **summed** main term; the
per-prime main term `m_p=2^{ω'_p}/φ_p` appears as its summand (no separate
per-prime definition in Lean):

```lean
/-- All squarefree divisors of 4^p - k in class a_p (even M allowed). -/
noncomputable def allSqfreeDivsFour (k : ℤ) (p : ℕ) : Finset ℕ :=
  (((4 : ℤ) ^ p - k).natAbs.divisors).filter (fun M =>
    Squarefree M ∧ M ≡ discLogFour k p [MOD ordFour p])

/-- ω'_p: prime divisors of 4^p - k not dividing d_p (all sizes, incl. 2). -/
noncomputable def omegaCoprimeFour (k : ℤ) (p : ℕ) : ℕ :=
  (((4 : ℤ) ^ p - k).natAbs.primeFactors.filter
    (fun q => ¬ q ∣ ordFour p)).card

/-- ν^{all}_p. -/
noncomputable def nuAllFour (k : ℤ) (p : ℕ) : ℕ :=
  (allSqfreeDivsFour k p).card

/-- Summed divisor main term M(X) = Σ_{p≤X} 2^{ω'_p}/φ(d_p). -/
noncomputable def divMainFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (2 : ℝ) ^ (omegaCoprimeFour k p) /
    (Nat.totient (ordFour p) : ℝ)

noncomputable def nuAllSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (nuAllFour k p : ℝ)

/-- **DivEquidHyp (base 4).** Signed averaged divisor equidistribution. -/
def DivEquidHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun X => nuAllSumFour k X - divMainFour k X) (divMainFour k)
```

Remarks. (i) The hypothesis is stated for the signed discrepancy
`Σν^{all}−divMain`, exactly the `HTADFour` shape; per-prime signed errors
`E_p=ν^{all}_p−2^{ω'_p}/φ_p` are the summands. (ii) Remaining
formalization work (not done here): the exact-formula lemma of §2 would
parallel `mainTermFour_sub_errFour_le` (`Phase15HDBridge.lean:194-324`)
with `charSumFour` replaced by `∏_{q∤d_p}(1+χ(q))` — new work is the
product expansion (§2 step 3) and the `N_p≠0` side condition (§1.2).
(iii) Divergence of `divMainFour` is **not** part of `DivEquidHypFour`
(matching `HTADFour`); in Lean it is the separate proved-implication
`tendsto_divMainFour_of_eventually_omega`
(`Phase38DivEquid.lean:98-101`), whose hypotheses are the §4.3 inputs.

## 6. Consequence: `ν^{all}_p>0` infinitely often **[PROVED, conditional]**

**Proposition.** Assume `DivEquidHypFour k` and
`Filter.Tendsto (divMainFour k) atTop atTop`. Then
`∀ B, ∃ p>B, p∈admissibleFourPrimes k ∧ 0<nuAllFour k p`. (This is
`exists_gt_of_DivEquid` in `Phase38DivEquid.lean:187-188`.)

*Proof.* `Σ_{adm≤X}ν^{all} = divMainFour + (signed error sum)` (definition
chase). `IsLittleO` with `ε=1/2` gives eventually
`|error sum|≤½·divMainFour` (main sum `≥0`, `divMainFour_nonneg`), so
`Σν^{all}≥½·divMainFour→∞`.
If `ν^{all}_p=0` for all admissible `p>B`, then `Σν^{all}(X)` is constant
for `X≥B` (monotonicity of `admLeFour` + `Finset.sum_subset`, exactly as
`nuSumFour_eq_of_forall_zero_gt`, `Phase15HDBridge.lean:340-352`),
contradiction. ∎

The divergence hypothesis follows from the two §4.3 inputs (eventual
`ω'_p≥1`; `Σ_{P_k}1/p→∞`), both OPEN. So: DivEquidHyp + (abc-quality
non-smoothness) + (reciprocal divergence) `⇒ ν^{all}_p>0` i.o. — a genuine
but purely divisor-counting infinitude, with no `A(k)` content (§7).

## 7. The sharpness gap: divisor hits are not `A(k)` elements

### 7.1 What `A(k)` membership needs

By the Phase 10 criterion (`Phase10ReciprocalNetworks.lean:297-309`, via
Phase 11 `composite_spectrum_mem_A`): for even `k`, prime `p>2`, `M>1`
**odd**, `gcd(p,M)=1`, `M∣4^p−k`, `M≡a_p (mod d_p)`:
`2pM∈A(k) ⟺ CompositeSharp p M`. For squarefree `M` this is ord-Korselt,
`∀r∣M: ord_r(k)∣M−1` (Phase 36 §1.3; prime-power form and the no-lift
obstruction for `e≥2`: Phase 37 §1). Classify the hits counted by
`ν^{all}_p`:

| hit type | in `ν^{all}`? | gives `2pM∈A(k)`? |
|---|---|---|
| `M=1` | yes (iff `a_p≡1`) | no (`M>1` required) |
| even `M` | yes | no (oddness required; in Lean's `CompositeSharp`, `r=2` gives `orderOf(4:ZMod 2^e)=0∤p(M−1)`, Phase 37 §1.2 rem. (b)) |
| odd prime `M=q` | yes | yes, sharp automatically (`ord_q(k)∣q−1`); this is prime supply (HT-AD sector) |
| odd composite squarefree `M` | yes | iff ord-Korselt holds — generically **no** (§7.2) |
| `p∣M` | possible | no (`gcd(p,M)=1` required) |

So `ν^{all}_p>0` certifies only that *some* row-1/2/4 (or 3) hit exists.
DivEquidHyp controls the sum of all rows; it does not locate a row-3/4-sharp
hit at any `p`.

### 7.2 Quantifying the sharp fraction **[HEURISTIC]**

Per-`p` expected counts (class factor `1/φ_p` applied to no-class counts,
Phase 36 §3.3):

```
E[ν^{all}_p]            ≈ 2^{ω'_p}/φ_p  =: m_p,
E[prime hits]           ≈ ω_p^{big}/φ_p   (big primes q>p, q∤d_p),
E[sharp-comp hits]      ≈ C_{k,p}/φ_p,   Σ_{adm} C_{k,p}/φ_p ≈ C_k·S(X),
```

where `C_{k,p}` is the (deterministic, `O(1)`-average) number of sharp
composite divisors of `N_p` and `C_k` its dual compat-filtered constant
(Phase 36 §3.2, Phase 37 §2.4: `C_k=Σ_{M compat,sharp}1/φ(lcm f_r)`,
`f_r=ord_r(k)`). Ratios per `p`:

```
sharp-comp / all  ≈  C_{k,p}/2^{ω'_p}  → 0 exponentially in ω'_p,
primebig   / all  ≈  ω_p^{big}/2^{ω'_p} → 0.
```

On the corrected scale (`2^{ω'_p}` polynomial in `p`) the suppression is
polynomial; on the brief's stipulated `(log X)³` scale the summed ratios
`C_k·loglog X/(log X)³` and `log X/(log X)³` still `→0`. Per subset, the
mechanism is Phase 37 §2.2: a sharp pair with orders `f_1,f_2`,
`L=lcm(f_1,f_2)`, has model probability `φ(f_1)φ(f_2)/φ(L)²`
(= `φ(gcd)/φ(L)` by the `φ`-lcm identity) *times the deterministic size
guard* `f_i≤(∏_{j≠i}q_j)−1`; larger subsets are handled in dual form
(compat probability `φ(L)/∏φ(f_i)`, expected `C`-weight `1/φ(L)³` per
specimen, Phase 37 §2.4). Crucially `C_k` may be `0`: computed
`C_k^{(600)}=0` for `k∈{36,18,10,6}` (every sharp subset with `f≤600` is
CRT-incompatible), heuristic totals `C_36~10^{-2}`, `C_18,C_6~10^{-3}`,
`C_10≪10^{-3}}`, possibly `0` in total (Phase 37 §2.5–2.6). Expected
sharp-compound hits by `X=10^6`: `≲0.03` even for `k=36`.

### 7.3 Computed counterexamples: `ν^{all}_p>0` with no sharp hit **[COMPUTED]**

From the §8 census (complete-factorisation subset; `ν^{sharp,odd,>1}` =
odd `M>1`, `gcd(M,p)=1`, squarefree, sharp i.e. ord-Korselt, in class):

| `k` | `p` | `d_p` | `a_p` | `ω'_p` | `m_p` | `ν^{all}_p` | in-class `M` | sharp odd `>1` |
|---|---|---|---|---|---|---|---|---|
| 36 | 23 | 11 | 9 | 5 | 3.2 | 2 | `322639=19·16981`, `1353245080339` | 0 |
| 36 | 19 | 9 | 5 | 4 | 2.667 | 2 | `524282` (even), `6247225157` | 0 |
| 6 | 19 | 9 | 7 | 3 | 1.333 | 1 | `274877906938` (even) | 0 |
| 6 | 71 | 35 | 26 | 5 | 1.333 | 2 | two large composites | 0 |
| 18 | 103 | 51 | 35 | 6 | 2.0 | 3 | three composites (1 even) | 0 |

In total 8 of the 23 complete values have `ν^{all}_p>0` but **zero**
eligible sharp hits, while `Σν^{all}=39` decomposes as
`Σ(M=1)=2`, `Σ(even)=14`, `Σ(odd sharp>1)=5` (all prime-big; sharp
composite `0` for every `k`). At those `p`, every squarefree in-class
divisor is ineligible for Phase 10, so the `ν^{all}` hit produces no
`2pM∈A(k)` certificate. (Non-squarefree sharp `M` at the same `p` are not
counted by `ν^{all}` and are not addressed by DivEquidHyp either; Phase 37
§1.4 shows they need no-lift squares, heuristically negligible.)

### 7.4 What would be needed instead

Sharp-restricted equidistribution: with
`ν^{sharp}_p=#{M>1 odd, gcd(M,p)=1, M∣N_p, M≡a_p, CompositeSharp p M}`
(all `M`, not only squarefree) and deterministic per-`p` main term
`m^{sharp}_p=(ω'_{odd,p}+C_{k,p})/φ_p` (prime divisors are always sharp;
`C_{k,p}` = no-class sharp-composite divisor count),

```
Σ_{p≤X} (ν^{sharp}_p − m^{sharp}_p) = o( Σ_{p≤X} m^{sharp}_p ),
```

plus `C_k>0` for the composite sector (or HT-AD for the prime sector).
`Σm^{sharp}` is `~log X + C_k·S(X)` heuristically — *smaller* than
`M(X)` by a polynomial (corrected scale) or `(log X)²` (stipulated scale)
factor, with relative tolerance `o(1)` against a far smaller main term,
and the sharp restriction destroys the product generating function
`∏(1+χ(q))` (Phase 36 §4: the indicator of `lcm(f_r)∣M−1` is a global
subset condition with no Euler factorisation). This is Phase 37's (M1):
HT-AD-strength, strictly finer than DivEquidHyp. DivEquidHyp's error
tolerance `o(M(X))` is vastly larger than the entire prime main term
`~log X` and sharp main term `~C_k loglog X`, so no decomposition argument
can extract supply from it.

## 8. Computational evidence **[COMPUTED]**

Script: `research/phase38/computational/phase38_divequid_probe.py`
(stdlib only; factorisation protocol adapted from Phase 36 §6: trial
division `≤10^6`, 12-base Miller–Rabin, bounded Pollard–Brent), output
`phase38_divequid_probe.json` (runtime 19.0s). Command:

```
python research/phase38/computational/phase38_divequid_probe.py --pmax 500 --ks 10,36,6,18 --trial 1000000 --pollard-steps 60000
```

*Synthetic character checks.* For prime moduli `d∈{5,7,11,13,17,19,23,29}`,
48 random instances (unit residues, random target `a`): brute-force subset
count `ν_a` vs character sum `(1/φ)Σ_χχ(a^{-1})∏(1+χ(q))` agree to
`<10^{-8}`; Parseval `Σ_χ|P_χ|²=φ·N_=` agrees to max error `2.9×10^{-11}`.
Validates the §2/§3 formulas and code paths (prime moduli only; the
general proof is §2).

*Actual census.* Admissible `p≤500`: 93 values across `k=10,36,6,18`;
complete-factorisation subset: 23 values (4/6/6/7 per `k`). Aggregates
over the complete subset (biased toward small/factorable `p`; illustrative
only, `p≤500` is tiny against any `log X` scale):

| `k` | complete | `Σm_p` | `Σν^{all}` | `ΣE_p` | `Σ|E_p|` | `ΣE_p²` | `√Σm_p` | sharp odd | sharp comp | prime big | even | `M=1` |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 10 | 4 | 6.32 | 6 | −0.32 | 0.32 | 0.05 | 2.51 | 1 | 0 | 1 | 2 | 1 |
| 36 | 6 | 18.78 | 17 | −1.78 | 5.96 | 10.26 | 4.33 | 3 | 0 | 3 | 5 | 0 |
| 6 | 6 | 6.98 | 5 | −1.98 | 4.11 | 4.27 | 2.64 | 0 | 0 | 0 | 4 | 0 |
| 18 | 7 | 9.73 | 11 | +1.27 | 4.73 | 6.20 | 3.12 | 1 | 0 | 1 | 3 | 1 |

`|ΣE_p|` is at or below the model fluctuation scale `√Σm_p` in each row
(no evidence against the CLT heuristic at this size, and none for it —
23 points cannot test an asymptotic). `RMS_a²/m_p` medians:
`0.81/0.65/0.67/0.83` (cf. model `1−1/φ_p`). Exactly one complete value
has `H_p` proper (`k=36,p=13`, index 2, `a_p∉H_p`, `E_p=−m_p=−2`, in line
with §3.4). Caveats: Miller–Rabin probable primes for large remainders;
complete subset is factorability-biased (Phase 36 §6 caveat); sharpness
checked via `pow(k,M−1,r)==1 ∀r∣M` (equivalent to `CompositeSharp` for
squarefree `M∣N_p`, Phase 36 §1.3, spot-verified in Phase 36).

## 9. Bottom line

- Exact formula **[PROVED]**: `ν^{all}_p−2^{ω'_p}/φ_p =
  (1/φ_p)Σ_{χ≠1}χ(a_p^{-1})∏_{q∣N_p,q∤d_p}(1+χ(q))`, with `q∣d_p`
  factors identically `1` and offending divisors unable to hit (§2).
- Parseval **[PROVED identity]**: `Σ_{χ≠1}|P_χ|²=φ_pN_=(p)−2^{2ω'_p}`;
  **[HEURISTIC]** diagonal+uniform evaluation gives per-`p` RMS
  `≈√m_p` (the `m_p²` principal-character term must be excluded, §3.3),
  conditional on `H_p` generating and `a_p` generic (§3.4).
- Summed **[HEURISTIC]**: fluctuation `√(Σm_p)=o(Σm_p)` under
  uncorrelatedness on either the stipulated `(log X)³` scale
  (`(log X)^{3/2}`) or the corrected polynomial scale (§4.1–4.2);
  cross-`p` covariance is the open core, with overlap sparsity **[PROVED]**
  but no applicable known theorem (§4.4–4.5).
- Consequence **[PROVED conditional]**: DivEquidHyp + divergence inputs
  (`ω'_p≥1` eventually; `Σ_{P_k}1/p→∞`) `⇒ ν^{all}_p>0` i.o. (§6).
- Gap **[HEURISTIC + COMPUTED]**: sharp fraction among hits
  `≈C_k/2^{ω'_p}→0` (composite) resp. `ω^{big}/2^{ω'_p}→0` (prime);
  8/23 computed values have `ν^{all}>0` with no sharp hit at all. Supply
  needs sharp-restricted equidistribution at HT-AD strength with main
  term `~log X`/`C_k loglog X`, not DivEquidHyp (§7).

**Verdict: [DivEquidHyp plausible via CLT heuristic | provable route:
none known; equivalent-strength to HT-AD for divisor sums].** It is a
clean, exactly-statable averaged equidistribution statement (§5) whose
truth is heuristically robust across scale models, but it neither is
provable by known large-sieve/Chebotarev/BV machinery nor, if assumed,
advances `A(k)` infinitude: the hits it produces are generically
non-sharp.

## References (in-tree)

- `ProofGen/Erdos479/Phase15HDBridge.lean:44-95` (`admLeFour`, `ordFour`,
  `discLogFour`, `bigPrimeDivsFour`, `mainTermFour`); `:207-213`
  (orthogonality step reused in §2); `:340-352` (bounded-hit prefix lemma
  pattern for §6).
- `ProofGen/Erdos479/Phase23HTAD.lean:304-311` (`HTADFour`, the signed
  `o(main)` shape §4/§5 mirror).
- `ProofGen/Erdos479/Phase38DivEquid.lean:37-61,98-101,187-188`
  (`allSqfreeDivsFour`, `omegaCoprimeFour`, `nuAllFour`, summed
  `divMainFour`, `DivEquidHypFour`, divergence implication, and the §6
  consequence `exists_gt_of_DivEquid`; parallel Phase 38 formalization).
- `ProofGen/Erdos479/Phase20AbcBridge.lean:89-93` (abc ⇒ eventual
  `ω_p≥1`), `:144-181` (`1/p≤1/φ(d_p)`, reciprocal divergence reduction;
  §4.3/§6 inputs).
- `research/phase36/PHASE36_COMP_THEORY.md` §1.3 (sharp = ord-Korselt),
  §3.1 (scale correction: `ω_p~log p`, `2^{ω_p}` polynomial), §3.2–3.3
  (dual constant, class factor), §4 (product form vs sharp restriction;
  subgroup obstruction), §5 (HT-AD-strength verdict), §6 (census incl.
  `k=36,p=13` data).
- `research/phase37/PHASE37_SHARP_THEORY.md` §1 (prime-power sharp
  theorem, no-lift), §2.2 (pair probability + size guard), §2.4–2.6
  (`C_k^{(600)}=0`, heuristic constants, `C_k·S(X)` scale), §3 (M1–M3
  moment inputs).
- Script/output: `research/phase38/computational/phase38_divequid_probe.py`,
  `phase38_divequid_probe.json` (§8).
