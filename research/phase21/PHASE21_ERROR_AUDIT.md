# Phase 21 — Error Clause Audit (S1: Error Clause Auditor)

**Status.** Audit only. **No Lean file was edited for this deliverable.** Python
scratch computation was used (outside the repository deliverable; methods and
limitations in §5.1 and Appendix B). Nothing below proves Erdős Problem 479,
`HDPrimeHalf k`, or `(solutionSet k).Infinite` for any `k`. Labels:
**[DERIVED]** = elementary derivation in this note, **[MATHLIB: present/absent]**
= checked against the pinned Mathlib tree (leanprover/lean4:v4.36.0,
`.lake/packages/mathlib/Mathlib`, grep method in Appendix A), **[HEURISTIC]** =
random-model estimate, not a theorem, **[COMPUTED]** = finite scratch check,
**[OPEN]** = not settled here.

**Verdict (forced choice among `PROVABLE | NEEDS-CHEBOREV/GRH |
FALSE-per-prime-averaged-OPEN`):**

> **FALSE-per-prime-averaged-OPEN**, with a red flag stronger than the label
> suggests: the per-prime clause `err ≤ main/2` is **false** (theorem, §1, with
> actual certified examples); the averaged clause over `p ≤ X` is **OPEN
> rigorously** (neither proved nor disproved here), is **not provable from
> current Mathlib**, and standard Chebotarev/GRH inputs — even if they existed
> in Mathlib, which they do not (§5) — do not address the object that would
> have to equidistribute. Under the standard random-residue heuristic the
> averaged clause is in fact expected to be **false**, with
> `Err(X)/Main(X) → ∞` (§5). `NEEDS-CHEBOREV/GRH` would be the right label only
> if the clause were heuristically true; it is not.

---

## 0. Setup (pinned definitions)

From `ProofGen/Erdos479/Phase15HDBridge.lean`:

- `ordFour p = orderOf (4 : ZMod p)` (line 48); write `d = d_p`, `φ = φ(d)`
  (`Nat.totient d`).
- `bigPrimeDivsFour k p` (line 57): distinct prime divisors `q > p` of
  `4^p - k` with `q ∤ d`; `omegaFour k p = ω(p)` its cardinality (line 61).
  Every such `q` is a unit mod `d` (`isUnit_cast_of_mem_bigPrimeDivsFour`,
  line 162).
- `charSumFour k p χ = T_p(χ) = Σ_{q} χ(q mod d)` (lines 71–73);
  `charSumFour_one : T_p(1) = ω(p)` (line 170).
- `mainTermFour k p = ω(p)/φ(d_p)` (line 76);
  `errFour k p = φ(d_p)^{-1} Σ_{χ≠1} ‖T_p(χ)‖` (lines 80–83).
- `mainFour k X`, `errSumFour k X`: sums over admissible `p ≤ X` (lines 86–91).
- `HDPrimeHalf k` (lines 104–106):
  `(mainFour k → atTop) ∧ (∃ X₀, ∀ X ≥ X₀, errSumFour k X ≤ (1/2)·mainFour k X)`.
- Proved unconditionally there: `mainTermFour k p − errFour k p ≤ ν(p)`
  (`mainTermFour_sub_errFour_le`, line 194), hence summed
  `mainFour − errSumFour ≤ nuSumFour`, and `err = o(main) ⇒` error-half
  (`eventually_errSumFour_le_half_of_isLittleO`, line 428).
- Phase 20 (`Phase20AbcBridge.lean:233`,
  `tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`): under abc,
  `Σ_{p∈P_k} 1/p` divergence implies the first clause `Main → ∞`. The second
  (error) clause is untouched by Phase 20 and is the subject of this audit.

Throughout, fix admissible `p` (so `d ≥ 1`, `φ ≥ 1`) and write
`ω = ω(p)`, `φ = φ(d_p)`, `T_χ = T_p(χ)`, `N_a = #{q ∈ bigPrimeDivsFour :
(q : ZMod d) = a}` for `a ∈ (ZMod d)ˣ`. Then `Σ_a N_a = ω`.

---

## 1. Per-prime worst case: ratio `φ − 1`, and the clause is false per prime

**[DERIVED]** Trivial bound: `‖T_χ‖ ≤ ω` for every `χ` (triangle inequality +
`DirichletCharacter.norm_le_one`). Summing over the `φ − 1` characters
`χ ≠ 1` (`DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity`,
Orthogonality.lean:42):

```
err_p ≤ (φ − 1)/φ · ω = (φ − 1) · main_p .
```

This is best possible from `|T_χ| ≤ ω` alone, and it is **attained**:

**Concentrated example `ω = 1`.** If `bigPrimeDivsFour = {q₀}` (single
divisor, necessarily a unit mod `d`), then `T_χ = χ(q₀)` and
`‖T_χ‖ = 1` for **every** `χ` (`DirichletCharacter.unit_norm_eq_one`,
Bounds.lean:35). Hence

```
err_p = (φ − 1)/φ,     main_p = 1/φ,     err_p / main_p = φ − 1 .
```

So `err_p ≤ main_p/2` fails whenever `φ ≥ 2` (ratio `≥ 1 > 1/2`), and the
ratio is unbounded as `φ → ∞`. The `ω = 1` case is not an artificial
configuration: it occurs for actual admissible `p`.

**[COMPUTED, deterministic]** Exhaustive trial-division factorisation
(all divisors tested up to the square root of the residual cofactor, so the
primality/factorisation claims below are exact, not probabilistic):

| `k` | `p` | `d_p` | `φ` | `4^p − k` factorisation | `ω` | `main` | `err` | ratio |
|---|---|---|---|---|---|---|---|---|
| 14 | 11 | 5 | 4 | `2 · 5 · 419429` | 1 (`q=419429 ≡ 4`) | 1/4 | 3/4 | **3** |
| 20 | 11 | 5 | 4 | `2² · 1048571` | 1 (`q=1048571 ≡ 1`) | 1/4 | 3/4 | **3** (and `ν=0`) |
| 18 | 7 | 3 | 2 | `2 · 7² · 167` | 1 (`q=167 ≡ 2`) | 1/2 | 1/2 | **1** (and `ν=0`) |

(Admissibility: `ord₁₁(4)=ord₁₁(14)=5`, `a_p=4`; `ord₁₁(4)=ord₁₁(20)=5`,
`a_p=3`, `ν=0` since `q ≡ 1 ≢ 3 (mod 5)`; `ord₇(4)=ord₇(18)=3`, `a_p=1`,
`ν=0`. For `k=14` the unique `q` is even a hit, `ν=1`: hits do not rescue the
per-prime ratio.)

Larger fully-factored examples from the scratch run (probabilistic
Miller–Rabin/Pollard–Rho, Appendix B; treat as **[COMPUTED]** evidence, not
certificates): `k=18, p=71, φ=24, ω=1`, ratio `23`; `k=−10, p=53, φ=12, ω=1`,
ratio `11`.

Edge cases: `ω = 0` gives `err = main = 0`; `φ = 1` (`d ∈ {1,2}`) gives
`err = 0` (empty character sum). Neither affects the conclusion.

**Conclusion.** Per-prime `err ≤ main/2` is **FALSE in general**. The
`HDPrimeHalf` error clause is genuinely an averaged statement over `p ≤ X`,
and any proof must exploit cancellation/averaging that is invisible to the
per-prime character bound.

---

## 2. Parseval identity: available in Mathlib in derivable form, and what it forces

### 2.1 The identity and its Mathlib status

**[DERIVED]** For fixed admissible `p`:

```
Σ_{χ mod d} ‖T_χ‖² = φ · Σ_a N_a²,        Σ_{χ≠1} ‖T_χ‖² = φ·Σ_a N_a² − ω².   (P)
```

*Derivation.* Group `T_χ = Σ_a N_a χ(a)` over units `a`. Expand
`‖T_χ‖² = T_χ · conj(T_χ)`; for a unit `a`, `conj(χ(a)) = χ(a)⁻¹ = χ⁻¹(a)`
(norm `1`: `DirichletCharacter.unit_norm_eq_one` Bounds.lean:35;
`Complex.inv_eq_conj` Analysis/Complex/Basic.lean:359;
`MulChar.inv_apply'` NumberTheory/MulChar/Basic.lean:328). Then

```
Σ_χ ‖T_χ‖² = Σ_{a,b} N_a N_b Σ_χ χ(a) χ(b)⁻¹
           = Σ_{a,b} N_a N_b Σ_χ χ(a b⁻¹)
           = φ · Σ_a N_a²,
```

using `DirichletCharacter.sum_characters_eq`
(Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:71:
`Σ_χ χ(x) = φ if x = 1 else 0`), and subtracting the principal term
`‖T_1‖² = ω²` (`charSumFour_one`, Phase15HDBridge.lean:170).

**[MATHLIB: present in pieces, absent as a named lemma.]** There is **no**
named Parseval identity for Dirichlet-character sums in the pinned tree:
the whole `NumberTheory/DirichletCharacter/` directory is
`Basic/Bounds/GaussSum/Orthogonality.lean`, and a grep for `Parseval` under
`NumberTheory/` hits only the unrelated q-expansion Parseval in
`ModularForms/Bounds.lean`. But every ingredient above is present
(`sum_characters_eq`:71, `sum_char_inv_mul_char_eq`:82,
`card_eq_totient_of_hasEnoughRootsOfUnity`:42, `unit_norm_eq_one`,
`norm_le_one`), so (P) is a short finite-sum manipulation (`Finset.sum_comm`
twice) by Mathlib standards — derivable in perhaps 30–60 lines of Lean, not
formalised anywhere in the project as of this audit. It is **not** the
bottleneck; §2.3 shows it is an obstruction tool, not a proof tool.

### 2.2 ℓ¹ vs ℓ² bounds that (P) gives

Write `S₂ = Σ_a N_a²`. Two elementary lower bounds on `S₂`:
`S₂ ≥ ω²/φ` (Cauchy–Schwarz over the `φ` unit classes; equality iff all
`N_a` equal) and `S₂ ≥ ω` (each `N_a` is a non-negative integer, `N_a² ≥ N_a`;
equality iff all residues distinct). From (P), with
`ℓ¹ = Σ_{χ≠1}‖T_χ‖`, `ℓ² = √(Σ_{χ≠1}‖T_χ‖²)`:

```
err_lb := main_p · √(φS₂/ω² − 1)  ≤  err_p  ≤  main_p · √((φ−1)(φS₂/ω² − 1)) =: err_ub
```

(`ℓ² ≤ ℓ¹ ≤ √(φ−1)·ℓ²`; `ℓ² ≤ ℓ¹` is `Finset.sum_sq_le_sq_sum_of_nonneg`-type,
the upper bound is Cauchy–Schwarz `sq_sum_le_card_mul_sum_sq`,
Algebra/Order/Chebyshev.lean:143, resp. `sum_mul_sq_le_sq_mul_sq`,
Algebra/Order/BigOperators/Ring/Finset.lean:171.) Introduce the discrepancy

```
D_p := φ·S₂/ω² − 1  ≥ 0        (ω > 0;  D_p = 0 iff N_a constant),
```

so `err_p ∈ [main_p·√D_p, main_p·√((φ−1)D_p)]`. Immediate consequences:

- **(Necessary condition, per prime.)** `err_p ≤ main_p/2 ⟹ D_p ≤ 1/4` (from
  `ℓ² ≤ ℓ¹`) and in fact `S₂ ≥ ω` gives `φ ≤ 5ω/4`, i.e.

  ```
  err_p ≤ main_p/2  ⟹  ω ≥ (4/5)·φ   and   S₂ ≤ (5/4)·ω²/φ.
  ```

  A per-prime half bound needs at least ~`φ` prime divisors spread almost
  perfectly evenly over the `φ` classes.
- **(Ratio explosion in the sparse regime.)** If `ω ≤ φ`, `S₂ ≥ ω` gives
  `err_p/main_p ≥ √(φ/ω − 1)`. If residues are distinct (`S₂ = ω`), the
  Cauchy–Schwarz upper ratio is `√((φ−1)(φ/ω − 1)) ≍ φ/√ω` — see §5.
- **(Averaged necessary condition.)** Summing the ℓ² lower bound:
  `Σ_p main_p·√D_p ≤ Err(X)`. Hence `Err(X) ≤ (1/2)Main(X)` forces the
  main-weighted mean of `√D_p` to be `≤ 1/2`; in particular (Markov) at least
  half of the `Main(X)` weight must come from primes with `D_p ≤ 1`, hence
  with `ω(p) ≳ φ(d_p)` and near-constant `N_a`. The error clause, if true,
  is carried by primes with **at least order-`φ` many** large prime divisors
  of `4^p − k`, almost equidistributed mod `d_p`. §5 shows typical `ω(p)`
  is `≍ log p` while `φ(d_p)` is typically a power of `p` — the opposite
  regime.

### 2.3 Can a Cauchy–Schwarz averaged bound work? No.

The natural attempt: bound `Σ_{p≤X} err_p` via the per-prime Cauchy–Schwarz
upper bound, `err_p ≤ √((1−1/φ)(S₂ − ω²/φ)) ≤ √S₂`, then control
`Σ_p S₂(p)`. Expanding,

```
Σ_{p≤X} S₂(p) = Σ_{p≤X} ω(p)  +  #{(p,q,r) : q≠r ∈ bigDivs_p, q ≡ r (mod d_p)}
                 └─ diagonal ─┘   └──────── collisions ────────┘
```

Even in the best case (no collisions, `S₂ = ω`), `Σ_p √S₂(p) ≈ Σ_p √ω(p)`
is to be compared with `(1/2)Σ_p ω(p)/φ(p)`. Termwise this needs roughly
`√ω ≲ ω/φ`, i.e. `ω ≳ φ²` — far stronger than the necessary `ω ≳ φ` above,
because Cauchy–Schwarz loses a `√φ` between ℓ¹ and ℓ² (the random-model ℓ¹
is genuinely `≍ √φ · ℓ²`, §5, so this loss is not an artefact). Applying
Cauchy–Schwarz again over `p` to use `Σ S₂` only adds a factor
`√#{p ≤ X}`. And the trivial bound `S₂ ≤ ω²` (all divisors in one class)
gives `Σ err ≤ Σ ω`, useless against `Σ ω/φ`.

So: **no elementary ΣₚΣₐN² bound yields `Σ err ≤ (1/2)Σ main`.** The needed
input is not a bound on `Σ S₂` in absolute terms but a *relative* statement
`S₂(p) = (1+o(1))ω(p)²/φ(p)` on the primes carrying `Main` weight — i.e.
equidistribution of the divisor residues `N_a` with discrepancy small
relative to the mean `ω/φ`, which itself requires `ω/φ → ∞` on those primes
(integer rounding alone gives `D_p ≍ φ/ω` for random residues). Precisely,
err `= o(main)` per contributing prime needs (random-model ℓ¹ ≍ √(φD)·main)

```
φ·S₂/ω² − 1 = o(1/φ),   i.e.  Σ_a (N_a − ω/φ)² = o(ω²/φ²) = o(mean²),
```

with `ω(p)/φ(d_p) → ∞`. This is a Hooley-type divisor-equidistribution
statement for the prime divisors of the specific integers `4^p − k`, modulo
the varying modulus `d_p`, on a subsequence where `φ(d_p) ≪ ω(p)`.

### 2.4 Why standard Chebotarev / GRH / large-sieve inputs do not supply this

- **Chebotarev in `Q(ζ_d, k^{1/d})` (or any fixed/varying Kummer field)**
  counts *all* primes `q ≤ y` with a Frobenius condition. The sum `T_p(χ)`
  runs over the ~`log p` primes `q` **dividing the single integer**
  `4^p − k`, satisfying `4^p ≡ k (mod q)` — a discrete-log condition modulo
  `ord_q(4)`, not a Frobenius condition in `Q(ζ_d, k^{1/d})` (which encodes
  power-residue conditions on `k` mod `q`). Encoding `q | 4^p − k` by
  Frobenius forces the exponent `p` into the field (`Q(ζ_p, k^{1/p})`-type),
  with degree/discriminant growing in `p`, while the available range is
  `q ≤ 4^p`; for the `d`-aspect field,
  `log Δ ≫ φ(d)² log φ(d)` already exceeds `log(4^p) ≍ p` at the minimal
  `d_p ≍ log p` (Phase 12, §2(iii)/§4). And `d_p` varies with the summand.
- **GRH-level character-sum bounds** (Pólya–Vinogradov, Burgess, explicit
  formula for `ψ(x; d, a)`) control sums over *all* integers/primes in an
  interval or progression. In the `q`-aspect the range `4^p` vs modulus
  `d_p ≤ p` is comfortable — but `T_p(χ)` is a sum over a thin divisor set,
  not over the interval; GRH for Dirichlet L-functions says nothing about
  the residues of the prime factors of one specific integer. (Phase 11
  §3.4, Phase 12 §4 make the same point for Bombieri–Vinogradov/BDH.)
- **Large sieve** averaging `(1/X)Σ_p |T_p(χ_p)|²` collapses by Parseval to
  the collision count in §2.3 — which *is* the original correlation
  (`q, r | 4^p − k`, `q ≡ r (mod d_p)`). Standard large-sieve ranges fail:
  detecting `q | 4^p − k` by characters mod `q` needs moduli up to `4^p`
  against a summand range of length `p` (`Q² ≫ N`); detecting
  `q ≡ a_p (mod d_p)` needs characters whose modulus depends on the
  summand, with `a_p` a discrete logarithm, not `χ(p)` for fixed `χ`
  (Phase 11 §3.3, Phase 12 §4).

**Exactly what is needed** (if the clause is to be proved at all): a
uniform Hooley-type theorem — prime divisors of `4^p − k` (for `p ∈ P_k`)
equidistribute modulo `d_p` with `Σ_a (N_{p,a} − ω/φ)² = o(ω²/φ²)` on a
main-carrying subsequence with `ω(p)/φ(d_p) → ∞`. No standard theorem
(Chebotarev in the prompt's field, GRH bounds, large sieve) is of this
shape; each fails on at least one of: thin divisor set vs all primes,
varying modulus, discriminant/range, exponent-in-field.

---

## 3. Mathlib inventory (grep-verified, pinned tree v4.36.0)

Method: literal/regex grep over `.lake/packages/mathlib/Mathlib/**/*.lean`
for `PolyaVinogradov|Pólya|largeSieve|LargeSieve|zeroFree|zero-free|
explicitFormula|Chebotarev|Bombieri|Vinogradov|Burgess|SiegelWalfisz|GRH`,
plus targeted name searches. Hit counts are in Appendix A. A 0-hit grep is
evidence of absence under those spellings, not a proof over all aliases;
entries below were cross-checked against the files that would contain them.

### Present

| Item | Names / location |
|---|---|
| Character orthogonality | `DirichletCharacter.sum_characters_eq` (Orthogonality.lean:71), `.sum_char_inv_mul_char_eq` (:82), `.card_eq_totient_of_hasEnoughRootsOfUnity` (:42), `.exists_apply_ne_one_of_hasEnoughRootsOfUnity` (:52) |
| Trivial character bounds | `DirichletCharacter.unit_norm_eq_one` (Bounds.lean:35), `.norm_le_one` (:44); primitive Gauss-sum norm `DirichletCharacter.norm_gaussSum_stdAddChar` (LSeries/Nonvanishing.lean:460) — complete sums only, irrelevant to divisor sums |
| Euler product (Re s > 1 only) | `DirichletCharacter.LSeries_eulerProduct_hasProd/_tprod` (EulerProduct/DirichletLSeries.lean:114–125); generic `EulerProduct.eulerProduct_hasProd` (EulerProduct/Basic.lean:175) |
| L continuation, functional equation, nonvanishing on Re ≥ 1 | `DirichletCharacter.LFunction_eq_LSeries`, `completedLFunction_ne_zero_of_one_le_re`, `LFunction_ne_zero_of_one_le_re` (Nonvanishing.lean:404–427) — boundary line only, **no quantitative zero-free region** |
| Dirichlet theorem + PNT in AP, **fixed** modulus | `Nat.forall_exists_prime_gt_and_eq_mod`, `Nat.infinite_setOfPred_prime_and_eq_mod` (LSeries/PrimesInAP.lean:60–64); `Nat.isEquivalent_primeCounting` and `Nat.isEquivalent_card_prime_modEq` (LSeries/WeakPNT.lean:143,166) — no uniformity/error term in `q` |
| Finite Cauchy–Schwarz | `sq_sum_le_card_mul_sum_sq` (Algebra/Order/Chebyshev.lean:143), `sum_mul_sq_le_sq_mul_sq` (Algebra/Order/BigOperators/Ring/Finset.lean:171), `norm_inner_le_norm` (Analysis/InnerProductSpace/Basic.lean:454) |
| (Abstract) Selberg sieve | `SelbergSieve` upper-bound sieve framework (NumberTheory/SelbergSieve.lean) — no large sieve, and §2.4 obstructions apply regardless |

### Absent (0 hits, except where noted)

| Item | Status |
|---|---|
| GRH for Dirichlet L-functions | **Absent.** Only `RiemannHypothesis : Prop` for `ζ` alone (LSeries/RiemannZeta.lean:185, a definition, unproved); `GRH`, `generalizedRiemann*`: 0 hits |
| Quantitative zero-free regions | **Absent.** `zeroFree*`, `zero-free`: 0 hits. Only Re ≥ 1 nonvanishing above |
| Explicit formula | **Absent.** `explicitFormula`: 0 hits |
| Pólya–Vinogradov | **Absent.** `PolyaVinogradov`/`Polya*Vinogradov`: 0 hits (naive `Polya` hits are `frobeniusPolyAux` substrings) |
| Burgess bound | **Absent.** 0 hits |
| Large sieve | **Absent.** `largeSieve`/`LargeSieve`: 0 hits |
| Bombieri–Vinogradov, Siegel–Walfisz (uniformity in modulus) | **Absent.** 0 hits |
| Chebotarev density theorem (effective or not) | **Absent.** `Chebotarev`, `Frobenius.*density`: 0 hits (consistent with Phase 20's audit) |
| Hooley-type divisor equidistribution | **Absent** (no such theorem in Mathlib at all) |

Even the *present* items do not touch the needed input: PNT-in-AP is for
fixed `q` with no error term; Euler products/nonvanishing are qualitative on
Re ≥ 1; and §2.4 shows the standard strengthenings (GRH, Chebotarev, large
sieve) would still not apply to the thin divisor set in the varying modulus
`d_p`. The Mathlib gap is therefore **twofold**: (i) the analytic machinery
is missing, and (ii) the missing machinery is not of the right shape for
`T_p(χ)` anyway.

---

## 4. Weaker averaged clauses that still suffice downstream

### 4.1 The supply proof quantitatively needs only *some* factor `< 1`

The Phase 15 supply argument (`hdPrimeHalf_unbounded`,
Phase15HDBridge.lean:355–376) uses, for a putative bound `B` beyond which
`ν(p) = 0`:

```
mainFour(X) − errSumFour(X) ≤ nuSumFour(X) = nuSumFour(B)   (summed ★, constancy)
errSumFour(X) ≤ (1/2)·mainFour(X)                            (HDPrimeHalf(ii))
mainFour(X) > 2·nuSumFour(B)                                  (Main → ∞)
⟹ contradiction.
```

Replace `1/2` by any fixed `c = 1 − δ < 1` (`0 < δ ≤ 1`): choose `X` with
`mainFour(X) > nuSumFour(B)/δ`; then
`δ·mainFour(X) ≤ mainFour(X) − errSumFour(X) ≤ nuSumFour(B) < δ·mainFour(X)`,
contradiction. Hence:

```
def Errδ (k : ℤ) (δ : ℝ) : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀, errSumFour k X ≤ (1 − δ) * mainFour k X
```

(possible Lean form; **not** added by this audit) together with
`mainFour k → atTop` implies `ReciprocalFourPrimeSupply k` for **every fixed
`δ > 0`**, with no uniformity in `δ`: `δ` may be arbitrarily small
(e.g. `10^{-100}`), at the cost of taking `X` larger (`Main(X) ≳ δ^{-1}`).
The existing proof needs only the threshold change
`2·nuSumFour(B)` → `nuSumFour(B)/δ` (and `hdPrimeHalf_solutionSet_infinite`
is unchanged). Note `δ = 1` (err `= 0` eventually) is the strongest case;
`δ > 1` is vacuous against `Main → ∞`, `err ≥ 0`.

**Sharpness at `δ = 0`.** Factor `c = 1` (`err ≤ main`), and a fortiori any
`c > 1` (`δ < 0`, "negative margin"), does **not** suffice: the abstract
per-prime data `main_p = err_p = 1`, `ν_p = 0` satisfy
`main − err ≤ ν` with equality, `Main(X) → ∞`, `err ≤ c·main` for all
`c ≥ 1`, yet no supply. (As a logical countermodel to deriving supply from
★★ + Err₀ alone; not claimed realisable by actual `4^p − k` data.) So
`δ > 0` fixed is exactly the dividing line for this proof shape.

### 4.2 Still weaker sufficient forms (for the record)

- **Liminf ratio form (ν-free, strictly weaker than every fixed `Errδ`):**
  `Main → ∞ ∧ ∃ c < 1, ∀ B, ∃ X ≥ B, errSumFour(X) ≤ c·mainFour(X)`.
  Suffices by the same proof: combine "`Main(X) > nuSum(B)/(1−c)` for all
  large `X`" (from `Main → ∞`) with a good `X` beyond that threshold (no
  monotonicity lemma needed).
- **Per-`B` gap form (logically weakest for this proof shape):**
  `∀ B, ∃ X ≥ B, mainFour(X) − errSumFour(X) > nuSumFour(B)`. This is
  exactly what the contradiction consumes; it mentions `nuSumFour`, so it
  is close to assuming the conclusion and is *not* recommended as the
  analytic target.
- **Signed form:** the proof only needs
  `Σ_{p≤X} ν(p) ≥ δ·Main(X)` (one-sided/rearranged), weaker than the
  absolute-value `Errδ`. But this is again `ν`-involving and essentially
  restates positive-density hits; not a cleaner analytic target.

**Recommendation.** The cleanest drop-in formalisation is the
`c`-parameterised uniform form

```
def HDPrimeLt (k : ℤ) (c : ℝ) : Prop :=
  Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop ∧
  ∃ X₀, ∀ X ≥ X₀, errSumFour k X ≤ c * mainFour k X      -- 0 ≤ c < 1
```

with the supply theorem proved once for all `c < 1` (localised change in
`hdPrimeHalf_unbounded`). It strictly generalises `HDPrimeHalf` (`c = 1/2`),
keeps the `err = o(main) ⇒ Err_c` bridge (`eventually_..._of_isLittleO`
generalises verbatim), and makes the quantitative dependence on `1−c`
explicit. **Caveat:** weakening the constant does not improve
plausibility — §5 shows the ratio is heuristically unbounded, so every
fixed `c < 1` (and the liminf form with any `c < 1`) is heuristically
false for the same reason. The parameterisation is a logical
sharpness improvement, not evidence.

---

## 5. Heuristic size: `err = o(main)` is implausible

**[HEURISTIC — random model, assumptions stated.]** Model the distinct prime
divisors of `4^p − k` exceeding `p` as a random set of size `ω` with residues
uniform mod `d_p`, independent across classes (collisions negligible when
`ω² ≪ φ`). Then:

- **Size of `ω(p)`.** A random integer `≤ 4^p` has expected number of
  distinct prime factors `> p` equal to
  `Σ_{p<q≤4^p} 1/q ≈ loglog(4^p) − loglog(p) = log p − loglog p + O(1)`,
  i.e. `ω(p) ≍ log p` typically.
- **Size of `T_χ`, `χ ≠ 1`.** Random walk of `ω` unit vectors:
  `E|T_χ|² = ω`, `E|T_χ| ≈ (√π/2)√ω ≈ 0.886√ω` (complex Gaussian; real
  characters `≈ √(2/π)√ω`). Hence

  ```
  Σ_{χ≠1} |T_χ| ≈ 0.886·(φ−1)·√ω,     err_p ≈ 0.886·√ω,
  (1/ω)·Σ_{χ≠1}|T_χ| ≈ 0.886·φ/√ω,    err_p/main_p ≈ 0.886·φ(d_p)/√ω(p).
  ```

- **Typical `φ(d_p)`.** `d_p = ord_p(4)` is the order of a fixed element mod a
  random admissible prime; typically a positive power of `p`
  (`d_p ≥ log₂(p−1)` always, by `prime_le_two_pow_orderOf_four_add_one`,
  Phase9ReciprocalOrders.lean:449, so `φ(d_p) → ∞` unconditionally, but
  typically `φ(d_p) = p^{α+o(1)}`). Under the model,
  `err/main ≈ φ/√(log p) → ∞` per prime.

Crucially, the divergence of `Main` in Phase 20 is driven (computationally,
94–98% of `S(10⁶)`) by **bounded-index** primes `(p−1)/d_p ≤ 10`
(Phase 20 reciprocal attack §6) — i.e. `d_p ≍ p`, `φ(d_p) ≍ p` up to
loglog factors, the regime *worst* for the error clause. There the
deterministic ℓ² bound of §2.2 already gives, for every such prime with
`ω ≤ φ`,

```
err_p / main_p ≥ √(φ/ω − 1),
```

and `ω = o(φ)` on bounded-index primes follows from elementary bounds
(`ω ≤ log(4^p+|k|)/log(p+1) = O(p/log p)` by the product bound, since the
distinct `q > p` divide `4^p − k`; `φ(d) ≫ d/loglog d` standard totient
lower bound, **not** in Mathlib by that name — only `Nat.totient_pos` /
`totient_le` are). So on the very subsequence that Phase 20 uses to get
`Main → ∞`, the per-prime error/main ratio provably tends to infinity
(modulo that standard totient bound, sketched here, not formalised).
Randomness is only needed to upgrade ℓ²-lower-bound `√(φ/ω)` to the true
`≍ φ/√ω`.

**What is *not* claimed:** a rigorous disproof of the averaged clause.
Even `Err_sub/Main_sub → ∞` on the bounded-index subsequence (which would
follow from the per-prime bound above *provided* `Main_sub → ∞`, by a tail
argument) does not by itself rule out `Err_total ≤ (1/2)Main_total`,
because Main weight from
small-order/large-`ω` exceptional primes (where `ω ≳ φ` and near-perfect
equidistribution is not excluded elementarily for individual `p`, e.g.
`k=10, p=13` in §1: `φ=ω=2`, `err=0`) could in principle offset it.
Controlling that exceptional Main weight is itself hard/open. The honest
statement is: **the averaged clause is open, heuristically false, and the
mechanism that makes `Main → ∞` work against it.**

### 5.1 Finite computation (illustrative only)

**[COMPUTED]** Scratch factorisation for `p ≤ 120`, `k ∈ {6,10,14,18,20,−6,−10}`
(method/limitations Appendix B). Complete-factorisation rows only;
incomplete rows (unfinished Pollard–Rho) excluded, so these sums are **not**
`errSumFour`/`mainFour` (omission bias both ways, admissible counts 4–7 per
`k`, tiny range — no asymptotic conclusion drawn). Purpose: confirm that
actual ℓ² lower-bound ratios routinely exceed 1, consistent with §2.2:

| `k` | complete rows | `Σmain` (complete) | `Σ err_lb` (ℓ²; exact for `ω≤1`) | ratio |
|---|---|---|---|---|
| 6 | 5 | 1.633 | 2.608 | 1.60 |
| 14 | 4 | 1.463 | 1.360 | 0.93 |
| 18 | 5 | 1.003 | 2.532 | 2.53 |
| −6 | 6 | 1.830 | 1.960 | 1.07 |
| −10 | 7 | 2.370 | 4.156 | 1.75 |
| 10 | 3 | 1.167 | 0.373 | 0.32 (3 rows, biased subset) |

Per-prime ℓ² ratios `√(φ/ω−1)` (distinct residues) e.g. `k=14, p=107`:
`φ=52, ω=4`, lower-bound ratio `3.46`; `k=−6, p=103`: `φ=32, ω=2`, ratio
`3.87`. The exact `err` is ≥ these lower bounds (and for `ω=1` equals
`φ−1` times main, §1).

---

## 6. Verdict and recommendations

1. **Per-prime error clause: FALSE (proved).** Ratio `φ−1` attained at
   `ω=1`, including certified actual examples (§1). No per-prime argument
   can supply `HDPrimeHalf(ii)`.
2. **Averaged error clause: OPEN, not provable now, heuristically false.**
   Parseval (derivable from Mathlib orthogonality, §2.1) converts it into a
   near-perfect equidistribution requirement (`ω ≳ φ`, `D_p` small on
   main-carrying primes, §2.2) that contradicts the typical regime
   (`ω ≍ log p ≪ φ(d_p)`) and specifically the bounded-index regime driving
   `Main → ∞`. Cauchy–Schwarz cannot reach it (§2.3). Standard
   Chebotarev/GRH/large-sieve inputs are absent from Mathlib (§3) *and*
   of the wrong shape for the thin divisor set (§2.4). A rigorous
   *disproof* of the averaged clause would require controlling exceptional
   small-`φ`/large-`ω` Main weight — identified here as an open
   sub-problem, not solved.
3. **Do not spend formalisation effort on GRH/Chebotarev infrastructure for
   this clause.** It would not apply even if built.
4. **Cheap, worthwhile formalisation (separate from proving the clause):**
   (a) the Parseval identity (P) and the ℓ² obstruction lemmas
   (`err ≥ main·√D_p`, `err ≤ main/2 ⟹ ω ≥ 4φ/5` per prime) — small,
   unconditional, and they make the barrier machine-checked;
   (b) the `HDPrimeLt c` generalisation (§4.1) — a local threshold change
   in `hdPrimeHalf_unbounded`, recording that any `δ > 0` works and
   `δ = 0` does not.
5. **Research-level question left open by this audit:** can the ℓ² lower
   bound on bounded-index primes, plus abc (`ω ≥ 1`) and `Σ1/p` divergence,
   be upgraded to a rigorous disproof of `Err_{1/2}` (control of
   exceptional Main weight)? If yes, `HDPrimeHalf` should be retired as a
   target and replaced by a signed/gap hypothesis (§4.2) or a different
   supply mechanism; if no, the obstruction is likely structural (cf.
   Phase 11/12 Hooley analysis) and the clause should be reported as
   heuristically false-but-open wherever it is used.

---

## Appendix A. Grep log (Mathlib, pinned tree)

Searched `.lake/packages/mathlib/Mathlib/**/*.lean` (v4.36.0):

- `PolyaVinogradov`, `largeSieve`, `zeroFree*`, `explicitFormula`,
  `Chebotarev`, `Bombieri`, `Burgess`, `SiegelWalfisz`, `GRH`: **0 hits** each.
- `RiemannHypothesis`: 1 hit — the `def` at LSeries/RiemannZeta.lean:185.
- `Vinogradov`: 0 hits (naive `Polya` substring hits are `frobeniusPolyAux`).
- `sum_char_inv_mul_char_eq`: Orthogonality.lean:18,82 (+ use in PrimesInAP.lean:223).
- `Parseval` in NumberTheory/: only `ModularForms/Bounds.lean` (q-expansions).
- `LSeries_ne_zero_of_one_lt_re`: LSeries/Dirichlet.lean:233;
  `LFunction_ne_zero_of_one_le_re`: LSeries/Nonvanishing.lean:404.
- `eulerProduct_hasProd` (Dirichlet): EulerProduct/DirichletLSeries.lean:114.
- `isEquivalent_primeCounting` / `..._card_prime_modEq`: LSeries/WeakPNT.lean:143,166.
- `sq_sum_le_card_mul_sum_sq`: Algebra/Order/Chebyshev.lean:143;
  `sum_mul_sq_le_sq_mul_sq`: Algebra/Order/BigOperators/Ring/Finset.lean:171.

## Appendix B. Computation method and limitations

Scratch Python (not part of the repo deliverable): sieve primes to `10⁶`;
admissibility via multiplicative order in `𝔽_p`; factorisation of
`|4^p − k|` by trial division (primes `≤ 2·10⁵`) then Miller–Rabin
(15 prime bases; probabilistic for the large remainders — rows relying on
it are labelled [COMPUTED], and the §1 table was re-verified by exhaustive
trial division) with Pollard–Rho (step cap `2·10⁵`, Floyd form); rows whose
factorisation did not complete were excluded from §5.1 sums. Range
`p ≤ 120`, seven values of `k`. Limitations: tiny range and counts (4–7
admissible `p` per `k`); incomplete-factorisation exclusion bias;
probabilistic primality for large cofactors other than the §1 certified
rows; `err_lb` is the ℓ² lower bound from (P) (exact only for `ω ≤ 1`,
where `err = (φ−1)/φ` is used). No conclusion in §5–§6 rests on asymptotics
from this data; it is illustrative of §2.2's deterministic bounds.
