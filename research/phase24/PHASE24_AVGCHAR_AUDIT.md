# Phase 24 (S2) — Averaged Character-Sum Audit for Erdős Problem 479

**Scope.** The averaged first-moment character-sum hypothesis
`AvgCharHypFour` (and its base-2 analogue): its precise definition, the
paper proof that it is equivalent to HT-AD (Phase 23, formalized:
`νSumFour − mainFour = o(mainFour)`), its strength relative to the
absolute-error hypothesis `errSumFour = o(mainFour)`, why pointwise
GRH-type character bounds cannot imply it, what a large-sieve-type
theorem would have to look like, and the exact Lean statements the lead
should formalize.

**Deliverable.** This file only. No Lean file was edited and no
`lake build` was run. Two scratch files under
`C:\Users\davea\AppData\Local\Temp\opencode\` were compiled with
`lake env lean <file>` (exit 0 each; two linter warnings in the
project-shaped file, noted in Appendix A): a generic norm-transfer +
pair-cancellation check, and a project-shaped replica (suffix `S`) of
the recommended definitions/identity/iff against the real Phase-23
definitions. Decisive snippets are pasted in Appendix A. Per
`AGENTS.md` §3–4 the lead must still `lake build` + `#print axioms`
after final edits; this audit claims no repo theorem.

**Tree concordance.** As read during this audit, the working tree
already contains `ProofGen/Erdos479/Phase24AvgChar.lean` implementing
the package recommended in §4 below (`AvgCharSumFour/Two`,
`AvgCharHypFour/Two`, per-prime identities, summed identities,
`HTADFour_iff_AvgCharHypFour` (+Two), complete chains; imported by
`ProofGen.lean:85`). §4 is therefore both the recommendation and an
audit of that file; discrepancies/options are flagged there.

**Labels.** `[PROVED-LEAN]` = kernel-checked in this project;
`[PROVED]` = paper derivation written out here;
`[SCRATCH]` = compiled by S2 in a temp file (Appendix A), not in repo;
`[AUDIT]` = grep/read of repo or `.lake/packages/mathlib`;
`[HEURISTIC]` = random-model size reasoning, not a theorem;
`[OPEN]` = not settled.

## 0. Executive verdict

| # | Claim | Verdict |
|---|---|---|
| 1 | `AvgCharHypFour ⟺ HTADFour` (resp. base 2), via the summed orthogonality identity and `‖(r:ℂ)‖ = ‖r‖` | **True** `[PROVED]` §1; norm form only, no `Main → ∞` or positivity side condition needed. Lean iff: `HTADFour_iff_AvgCharHypFour` as read in `Phase24AvgChar.lean:327-339`; S2 replica `[SCRATCH]` exit 0 |
| 2 | `errSum = o(main) ⟹ AvgCharHyp` | **True** `[PROVED-LEAN]` (Phase 23 `HTADFour_of_isLittleO_err` + iff). Two triangle inequalities are thrown away (over `χ`, then over `p`) |
| 3 | AvgCharHyp is genuinely weaker than `err = o(main)` | **True, strictly.** Sequence-level countermodel §2.2 (`main_j=1`, `dev_j=±1` alternating: charsum `≤1`, `errSum = Main`). In situ the `err` premise is heuristically **false** (Parseval, §2.2) while AvgCharHyp is heuristically true (Poisson scale `√Main`) |
| 4 | AvgCharHyp is weaker than HT-AD | **False.** It is HT-AD *exactly* repackaged (§1): the iff has no analytic content in either direction. The weakening is relative to the `err` input form only |
| 5 | Pointwise GRH-type bound `\|T_p(χ)\| ≤ C√ω_p log p` ⟹ AvgCharHyp (via triangle over `χ`, then `p`) | **False size-wise** `[HEURISTIC]` §2.3: the resulting bound is `≍ C·X√(log X) ≫ Main ≍ (log log X)^{O(1)}`. Even `\|T_p(χ)\| ≤ √ω_p` (Parseval RMS scale, no log) gives `≍ X/√(log X) ≫ Main`. Both cancellations — across `χ` (gain `~√φ_p`) and across `p` (gain `~√π_{P_k}(X)`) — are essential |
| 6 | Large sieve / BV / mean-value Dirichlet-polynomial API in Mathlib implies AvgCharHyp | **`[OPEN, no API]`.** Fresh grep §3: all absent (0 hits). Externally, standard forms have the wrong support/shape (§2.4) |

**Verdict: [AVGCHAR ≡ HT-AD]** — an exact repackaging (identity, no
strength gained or lost), and HT-AD/AvgCharHyp is a **strictly weaker
input form than `err = o(main)`**. AvgCharHyp remains **open**; the
repackaging buys character-analytic language for naming the missing
theorem, nothing more.

## 1. The hypothesis, defined precisely; AvgCharHyp ⟺ HT-AD

### 1.1 Notation (base 4; base 2 in §1.3)

For admissible `p` (`p ∈ admissibleFourPrimes k`, Phase 15): modulus
`d_p = ordFour p = orderOf (4 : ZMod p)`, `φ_p = Nat.totient d_p`,
target class `a_p = ((discLogFour k p : ℕ) : ZMod d_p)` (so
`4^{a_p} ≡ k (mod p)`, `0 ≤ a_p < d_p`, and `a_p` is a unit mod `d_p`
by `discLogFour_coprime`, h
`Phase15HDBridge.lean:143`), divisor set
`ℬ_p = bigPrimeDivsFour k p` (prime `q | 4^p − k` with `q > p`,
`q ∤ d_p`), character sum
`T_p(χ) = charSumFour k p χ = Σ_{q∈ℬ_p} χ(q mod d_p)`,
`ω_p = omegaFour k p = |ℬ_p|`, `ν_p = nuFour k p`,
`main_p = mainTermFour k p = ω_p/φ_p`.

**Per-prime identity (cast form) `[PROVED-LEAN pattern]`.** For every
admissible `p`:

```
((ν_p − main_p : ℝ) : ℂ)
  = (φ_p : ℂ)⁻¹ · Σ_{χ≠1 mod d_p} χ(a_p⁻¹) · T_p(χ)        (★4)
```

This is the internal `hdiffC` of Phase 23's
`abs_nuFour_sub_mainTermFour_le_errFour` (`Phase23HTAD.lean:138-144`),
where the norm bound was extracted as the theorem and the identity
discarded. Paper proof: orthogonality
`Σ_χ χ(a_p⁻¹)χ(q) = φ_p·1{a_p = q}` for `a_p` a unit
(`DirichletCharacter.sum_char_inv_mul_char_eq ℂ`,
`Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:82`),
summed over `q ∈ ℬ_p`, finite sums swapped, `χ = 1` term split off
(it contributes `ω_p`, via `charSumFour_one` and
`MulChar.one_apply` at the unit `a_p⁻¹`), divided by `φ_p ≠ 0`, and
`((main_p : ℝ) : ℂ) = (ω_p : ℂ)/(φ_p : ℂ)` subtracted.

**Definition (averaged character sum, base 4).**

```
AvgCharSumFour k X := Σ_{p ∈ admLeFour k X} (φ_p : ℂ)⁻¹
                        · Σ_{χ≠1 mod d_p} χ(a_p⁻¹) · T_p(χ)          : ℂ
AvgCharHypFour k   := (fun X => AvgCharSumFour k X)
                        =o[atTop] (fun X => ((mainFour k X : ℝ) : ℂ))   (AC4)
```

with `admLeFour k X` the admissible primes `≤ X` (`Phase15:44-45`).
Lean form (§4): `Asymptotics.IsLittleO Filter.atTop (AvgCharSumFour k)
(fun X => ((mainFour k X : ℝ) : ℂ))`.

**Summed identity `[PROVED]`.** For every `X`:

```
AvgCharSumFour k X = ((nuSumFour k X − mainFour k X : ℝ) : ℂ)     (S4)
```

*Proof.* Cast of the real finite difference:
`((Nu − Main : ℝ):ℂ) = Σ_{p≤X, adm} (((ν_p − main_p : ℝ)):ℂ)`
(push_cast/`Complex.ofReal_sub`, `Complex.ofReal_sum`,
`Finset.sum_sub_distrib` over the *same* finset `admLeFour k X` for
all three sums), then (★4) termwise (`mem_admLeFour_iff.mp hp |>.2`
supplies admissibility). Finite sums only — no limit interchange. ∎

### 1.2 The equivalence `[PROVED]`

**Theorem.** For every `k`, `AvgCharHypFour k ↔ HTADFour k`, where
`HTADFour k := IsLittleO atTop (fun X => nuSumFour k X − mainFour k X)
(mainFour k)` (`Phase23HTAD.lean:306-307`).

*Proof.* `IsLittleO` depends only on norms
(`Asymptotics.isLittleO_iff`,
`Mathlib/Analysis/Asymptotics/Defs.lean:185`:
`f =o[l] g ↔ ∀ ⦃c⦄, 0 < c → ∀ᶠ x in l, ‖f x‖ ≤ c·‖g x‖`). By (S4) and
`Complex.norm_real : ‖(r : ℂ)‖ = ‖r‖`
(`Mathlib/Analysis/Complex/Norm.lean:107`), at every `X`:

```
‖AvgCharSumFour k X‖_ℂ = ‖nuSumFour k X − mainFour k X‖_ℝ,
‖((mainFour k X : ℝ) : ℂ)‖_ℂ = ‖mainFour k X‖_ℝ.
```

Hence the two `∀ c > 0, ∀ᶠ X, ‖·‖ ≤ c·‖·‖` statements are identical
under rewriting; both directions are the same two rewrites. No
hypothesis is used: not `Main → ∞`, not eventual positivity of
`Main` (the norm form absorbs `Main X = 0` correctly), not anything
about `k`. ∎

Formalization notes: use the norm characterization, never
`isLittleO_iff_tendsto` (which needs a `g = 0 ⇒ f = 0` side
condition, false/unneeded at `Main X = 0`); the two `Complex.norm_real`
rewrites are the whole proof (§4, App. A).

### 1.3 Base-2 analogue

Identically shaped with `admLeTwo`, `ordTwo p = orderOf (2 : ZMod p)`,
`discLogTwo k p`, `charSumTwo`, `mainTermTwo`, `mainTwo`, `nuSumTwo`,
and `HTADTwo k` (`Phase23HTAD.lean:310-311`):

```
AvgCharSumTwo k X := Σ_{p ∈ admLeTwo k X} (φ(ordTwo p) : ℂ)⁻¹
                       · Σ_{χ≠1} χ(a_p⁻¹) · T_p(χ),
AvgCharHypTwo k   := AvgCharSumTwo k =o[atTop] (fun X => ((mainTwo k X : ℝ) : ℂ)),
(((ν_p − main_p : ℝ)):ℂ) = φ_p⁻¹ Σ_{χ≠1} χ(a_p⁻¹)T_p(χ)   (★2, p admissibleTwo)
AvgCharHypTwo k ↔ HTADTwo k.
```

One quantitative difference for §2.4: `d_p = ord_p(2) ≤ p − 1` (only
`ordTwo p ∣ p − 1`), whereas base 4 has the extra halving
`ordFour p ≤ (p−1)/2` ( `Phase15HDBridge.lean:450`, since
`4^{(p−1)/2} = 2^{p−1} = 1`). The "moduli `≤ X/2`" phrasing is
base-4-specific; base-2 level is `≤ X − 1`.

## 2. Strength comparison

### 2.1 `err = o(main)` ⟹ AvgCharHyp `[PROVED-LEAN]`

Phase 23 already has `HTADFour_of_isLittleO_err`
(`Phase23HTAD.lean:383-391`): per-prime `|ν_p − main_p| ≤ err_p`
(line 33-162 there, extracted), finite triangle over `p`,
`IsBigO.trans_isLittleO`. Composing with §1.2's iff gives
`err = o(main) ⟹ AvgCharHyp` (one-liner in §4; `[SCRATCH]`-verified).
Directly in character terms the loss is visible: triangle over `χ`
(`‖χ(a_p⁻¹)‖ ≤ 1`) turns `Σχ(a_p⁻¹)T_p(χ)` into
`err_p·φ_p = Σ_{χ≠1}|T_p(χ)|` — discarding all phase cancellation
across characters — then triangle over `p` discards cancellation
across primes. Each discard is quantitatively fatal (§2.3).

### 2.2 AvgCharHyp is strictly weaker than `err = o(main)` `[PROVED]` + in-situ warning

**Abstract countermodel** (separating the hypothesis *forms*, given
only the constraint `|dev_p| ≤ err_p`; realizability by actual
`4^p − k` data is neither claimed nor needed). Index the admissible
primes abstractly as `p_1, p_2, …` and set

```
main_j = 1,   dev_j = (−1)^j   (so ν_j = 1 + (−1)^j ∈ {0, 2} ≥ 0),
err_j  = 1  ≥ |dev_j|.
```

After `N` primes: `Main_N = N`, `errSum_N = N`, so
`errSum/Main = 1` for all `N` — **not** `o(1)`. But
`|Σ_{j≤N} dev_j| ≤ 1` (exact cancellation in pairs; `0` at even `N`),
so the signed/character first moment is `O(1) = o(Main_N)` —
**AvgCharHyp holds** (character sum `= 0` at even counts in this
model). Hence `(err = o) ⇏` converse, and as statements about
sequences satisfying the orthogonality constraint,
`err = o(main)` is **strictly stronger** than AvgCharHyp `[PROVED]`.
(The pair-cancellation finite-sum pattern is `[SCRATCH]`-compiled,
App. A.)

**In situ, the stronger premise is heuristically false** — this is
the load-bearing warning. Parseval over `χ` gives
`err_p ≥ √(main_p − main_p²)` whenever `ω_p ≤ φ_p`
`[PROVED-LEAN]` `sqrt_mainTermFour_sub_sq_le_errFour`
(`Phase21ErrorBridge.lean:167-170`): `Σ_χ|T_p(χ)|² = φ_p·#{pairs
q≡q'} ≥ φ_p·ω_p` (diagonal), subtract `χ=1`'s `ω_p²`, then
`(Σ_{χ≠1}|T|)² ≥ Σ_{χ≠1}|T|²`. Typically `main_p = ω_p/φ_p ≪ 1`, so
`err_p ≳ √main_p ≫ main_p` and `errSum/Main → ∞`-type behaviour is
expected (Phase 21 truncated diagnostics; Phase 23 §2.3). By
contrast AvgCharHyp is heuristically *true*: under a Poisson model
for `ν_p` (mean `main_p`), `Σ_p dev_p` fluctuates at scale
`√Main(X) = o(Main(X))` (Phase 22 §6.5). The intermediate form
`Σ_p|dev_p| = o(Main)` is also heuristically false
(`Σ_p√main_p ≍ √(π_{P_k}(X)·Main) ≫ Main`); do not route anything
through it.

So: **yes, genuinely weaker** — not merely a formal weakening of a
true statement, but a weakening from a (heuristically) false premise
to a (heuristically) true one. But by §1 it is *exactly* HT-AD:
proving AvgCharHyp and proving HT-AD are the same task.

### 2.3 Pointwise GRH-type bounds are far too weak `[HEURISTIC]` sizes

Suppose a hypothetical pointwise bound (call it GRH-type; note it is
**not** a standard GRH corollary here — `ℬ_p` is a set of prime
divisors of `4^p − k`, with no interval/AP structure for an
explicit-formula argument):

```
|T_p(χ)| ≤ C·√ω_p·log p    for all χ ≠ 1 mod d_p.          (GRH-pt)
```

Triangle over `χ` (there are `φ_p − 1` terms), then `log p ≤ log X`:

```
|dev_p| ≤ φ_p⁻¹(φ_p−1)·C√ω_p log p ≤ C√ω_p log p,
|Σ_{p≤X} dev_p| ≤ C(log X)·Σ_{p adm, ≤X} √ω_p.            (B)
```

Heuristic sizes `[HEURISTIC]`: typical `ω_p ≍ log p` (distinct prime
factors `> p` of a random integer `~4^p`:
`Σ_{p<q≤4^p} 1/q ≈ loglog(4^p) − loglog p ≈ log p`);
`π_{P_k}(X) ≍ c_k·X/log X` with `c_k > 0` (positive-density order
condition); `Main(X)` grows only polyloglogarithmically in the
Phase-17/22 fits (`main_lb` vs `log log X` slopes `1.22–3.08`,
`R² ≥ 0.992`; `S(X) = Σ1/φ(d_p) ≍ log log X`). Then

```
(B) ≍ C(log X)·(X/log X)·√(log X) = C·X·√(log X),
(B)/Main(X) ≍ X·√(log X)/(log log X)^{O(1)} → ∞,
```

faster than any polylog factor. Even if `Main` were `≍ log X`, the
ratio would still be `≍ X/√(log X)`. Dropping the `log p` entirely
(`|T_p(χ)| ≤ √ω_p`, the Parseval RMS scale, see below) only improves
(B) to `≍ X/√(log X)` — still `≫ Main`.

**Parseval says the same.** Orthogonality in `χ` gives
`Σ_χ|T_p(χ)|² = φ_p·#{q≡q′ (mod d_p)} ≥ φ_p·ω_p`, with heuristic
few-collisions `#{pairs} ≈ ω_p`, so
`Σ_{χ≠1}|T_p(χ)|² ≈ φ_p·ω_p` and RMS `|T_p(χ)| ≈ √ω_p`. Cauchy–Schwarz
over `χ≠1` then yields only `|dev_p| ≤ √V_p` where
`V_p = Σ_a (N_a − main_p)² ≈ ω_p` in the sparse regime — i.e.
`|dev_p| ≲ √ω_p` per prime, exactly (★4) with no gain. Summed
absolutely this is the same `≍ X/√(log X) ≫ Main`.

**What cancellation is actually needed, quantified.** Poisson-scale
sizes: `err_p ≍ √ω_p` (absolute `χ`-sum at RMS scale) versus
`|dev_p| ~ √main_p = √(ω_p/φ_p)` — cancellation across `χ` must gain
a factor `~√φ_p` per prime (phases `χ(a_p⁻¹)` against `T_p(χ)`).
And `Σ_p|dev_p| ~ Σ_p√main_p ≍ √(π_{P_k}(X)·Main(X))` versus
`|Σ_p dev_p| ~ √Main(X)` — cancellation across `p` must gain
`~√π_{P_k}(X)`. AvgCharHyp needs both gains simultaneously inside
the double sum `Σ_p φ_p⁻¹Σ_{χ≠1}χ(a_p⁻¹)T_p(χ)`; no absolute-value
majorant at natural scale (`errSum`, `Σ|dev|`, `Σ√ω_p`) is
`o(Main)`. This is the precise sense in which AvgCharHyp is a
*signed first-moment* statement, not a size statement.

### 2.4 Minimal sufficient form; what large-sieve-type theorem would imply it

**Minimal sufficient averaged form: AvgCharHyp itself** (equivalently
HT-AD, §1.2). Regrouping by modulus `e = d_p` (partition of admissible
`p ≤ X` by `d_p = e ≤ (p−1)/2 ≤ X/2`, base 4) exhibits it as a
mean-value-shaped signed first moment over varying moduli:

```
Σ_{e ≤ X/2} Σ_{χ≠1 (mod e)} Σ_{p ≤ X : d_p = e}
    φ(e)⁻¹ · χ(a_p⁻¹) · T_p(χ)   =   o(Main(X)).          (MV-exp)
```

A large-sieve-type theorem implying AvgCharHyp would have to be a
mean-value theorem for Dirichlet polynomials with all of: moduli
`e ≤ X/2` varying; coefficients `1{q ∈ ℬ_p}` **depending on `p`** —
the same index that determines the modulus `d_p` and the twist
`a_p`; support `q | 4^p − k` with `q` up to `~4^p` (length
`N ≍ 4^X`); and a *signed first-moment* conclusion with the main
term removed. Standard large sieve has the wrong shape on every
axis:

- **Wrong support.** Standard LS: fixed coefficients `a_n`, `n ≤ N`
  (typically `a_n = 1{n prime ≤ y}`), bound
  `Σ_{e≤Q}Σ_χ|Σ_n a_nχ(n)|² ≪ (N+Q²)Σ|a_n|²`. Here the coefficient
  of `χ(q)` is `1{q | 4^p − k}` with `p` tied to `(e, χ, a_p)` —
  no fixed sequence `a_q` exists. Reindexing by `q` instead:
  `q | 4^p − k ⇔ p ≡ α_q (mod ord_q(4))`, a condition on `p` modulo
  `ord_q(4)` which ranges up to `~q ≫ X` — dual moduli far beyond
  any Bombieri–Vinogradov level (`≤ X^{1/2}` for primes `≤ X`), and
  the averaging set is `p ∈ P_k`, not all primes.
- **Wrong length.** Even formally, `N ≍ 4^X` makes `(N+Q²)·(·)`
  dwarf `Main(X)²` (polyloglog scale) — and Cauchy–Schwarz over the
  `~Σ_{e≤X/2}φ(e) ≍ X²` pairs `(e,χ)` would additionally demand an
  `L²` bound `≪ Main²/X²`, far below natural scale.
- **Wrong moment.** LS/BV control second moments / absolute errors.
  Second moments cannot imply a signed first moment: abstract data
  `dev_p ≡ −main_p` (total failure: `ν_p = 0` for all `p`) has
  `Σdev_p² ≤ (max main_p)·Main ≍ Main` at natural Poisson scale
  (Phase 22 §6.3) — an `L²` bound at natural scale is compatible
  with complete failure of (MV-exp). Variance discards exactly the
  phases that make (MV-exp) true.

Conclusion: no standard-form LS/BV theorem implies AvgCharHyp; the
minimal sufficient input is the signed first-moment statement
itself. Any proof must supply signed cancellation in the double sum
by a mechanism outside the standard mean-value repertoire (correct
support, correct moment, `p`-dependent coefficients).

## 3. Mathlib check (fresh grep, this audit)

Searched `.lake/packages/mathlib/Mathlib` (case variants included):

| Sought API | Pattern | Result `[AUDIT]` |
|---|---|---|
| Large sieve inequality | `largeSieve`, `LargeSieve`, `large sieve` | **0 hits** — absent |
| Bombieri–Vinogradov | `Bombieri`, `Vinogradov` | **0 hits** in Mathlib — absent (repo-wide sole hit is a wishlist entry in `docs/1000.yaml` for a different theorem, no declaration) |
| Mean value for Dirichlet polynomials | `meanValue.*[Dd]irichlet`, `Dirichlet.*[Mm]ean`, `DirichletPolynomial`, `dirichletPolynomial` | **0 hits** — absent |
| Pólya–Vinogradov | `PolyaVinogradov`, `Pólya`, `Vinogradov` character bounds (in `NumberTheory/`) | **0 hits** — absent |

Present but insufficient `[AUDIT]`:

- Finite orthogonality (already consumed): `DirichletCharacter.sum_char_inv_mul_char_eq` (`Orthogonality.lean:82-83`), `sum_characters_eq` (`:71-77`), `card_eq_totient_of_hasEnoughRootsOfUnity` (`:42-45`). Identity, no size control.
- Trivial character bound: `DirichletCharacter.norm_le_one`, `unit_norm_eq_one` (`DirichletCharacter/Bounds.lean:35,44`) — gives only `|T_p(χ)| ≤ ω_p`.
- Gauss-sum norm `√N`: `norm_gaussSum_stdAddChar` (`LSeries/Nonvanishing.lean:460`) — single-character complete sums, wrong object.
- `SelbergSieve` structure (`NumberTheory/SelbergSieve.lean:77`): upper-bound sieve framework with assumed remainder estimates; no character cancellation, no lower-bound equidistribution.

## 4. Recommended Lean statements

Concordance: the file as read already contains items D1–D4/T1–T3 below
(`Phase24AvgChar.lean`), imports `Phase23HTAD`, opens `Classical`
(`:32`), and is wired into `ProofGen.lean:85` /
`Main.lean:56`. S2's independent scratch replica (suffix `S`,
Appendix A) used the same statements (error-direction `AvgCharSum =
cast` vs repo `cast = AvgCharSum`; iff direction reversed) and
compiled exit 0. Remaining optional items are flagged.

### D1. Averaged sums (ℂ-valued)

```lean
/-- The averaged character sum (base 4):
`Σ_{p≤X} φ(d_p)⁻¹ Σ_{χ≠1} χ(a_p⁻¹) T_p(χ)`. -/
noncomputable def AvgCharSumFour (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, (Nat.totient (ordFour p) : ℂ)⁻¹ *
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
      χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ

/-- Base 2: `admLeTwo`, `ordTwo`, `discLogTwo`, `charSumTwo`. -/
noncomputable def AvgCharSumTwo (k : ℤ) (X : ℕ) : ℂ := … (same shape)
```

Present at `Phase24AvgChar.lean:280-289`. ✓

### D2. Hypotheses (little-o against cast Main)

```lean
def AvgCharHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (AvgCharSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

def AvgCharHypTwo (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (AvgCharSumTwo k)
    (fun X => ((mainTwo k X : ℝ) : ℂ))
```

Present at `:292-299`. ✓ (Note: cast on the *right* side only —
`mainFour k : ℕ → ℝ` cast pointwise; no cast of `IsLittleO` itself.)

### T1. Per-prime identity (cast)

```lean
theorem nuFour_sub_mainTermFour_eq {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ) =
      (Nat.totient (ordFour p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ
-- + nuTwo_sub_mainTermTwo_eq (admissibleTwoPrimes), Phase24AvgChar:162-277
```

Present at `:34-149` (+Two). Implementation: Phase 23 proof truncated
at internal `hdiffC`; no new mathematics. `[SCRATCH]`-replicated for
base 4 (App. A). Optional cleanup: the retained `hS_le` blocks
(`:119-138`, `:247-266`) are dead in the identity proofs (they served
the discarded norm bound) and can be deleted. The negated form
`mainTermFour_sub_nuFour_eq` (`:152-160`) exists for Four only; add
the Two analogue only if a downstream use appears.

### T2. Summed identity

```lean
theorem cast_nuSumFour_sub_mainFour_eq (k : ℤ) (X : ℕ) :
    (((nuSumFour k X - mainFour k X : ℝ)) : ℂ) = AvgCharSumFour k X
-- + cast_nuSumTwo_sub_mainTwo_eq
```

Present at `:302-323` (`Complex.ofReal_sub/sum`,
`← Finset.sum_sub_distrib`, termwise T1 via
`mem_admLeFour_iff.mp hp |>.2`). ✓

### T3. The iff

```lean
theorem HTADFour_iff_AvgCharHypFour (k : ℤ) :
    HTADFour k ↔ AvgCharHypFour k  -- proof: isLittleO_iff ×2,
  -- rw [← cast_nuSumFour_sub_mainFour_eq, Complex.norm_real, Complex.norm_real]
-- + HTADTwo_iff_AvgCharHypTwo
```

Present at `:327-354`. ✓ `[SCRATCH]`-replicated (both directions,
App. A).

### T4 (optional, not in file as read). `err` corollary instance

```lean
theorem AvgCharHypFour_of_isLittleO_err {k : ℤ}
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour k) (mainFour k)) :
    AvgCharHypFour k :=
  (HTADFour_iff_AvgCharHypFour k).mp (HTADFour_of_isLittleO_err herr)
```

`[SCRATCH]`-verified pattern. Docstring should warn: premise
heuristically false (§2.2); logical comparison only. Same for Two.
Complete `AvgCharHyp` chains already present (`:358-375`). ✓

### Pitfalls (all hit or nearly hit during S2 scratch work)

1. **`χ(a_p⁻¹)` vs `χ̄(a_p)` vs `χ(a_p)`.** The orthogonality lemma
   is *already* in `a⁻¹` form: `Σ_χ χ(a⁻¹)·χ(b) = φ·1{a=b}`. Keep
   the term exactly `χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹)`.
   For unit `a`, `χ(a⁻¹) = conj(χ a) = (χ a)⁻¹`, so converting the
   *single* factor `χ(a_p⁻¹)` to `(starRingEnd ℂ) (χ a_p)` is safe
   (`hconj` pattern, `Phase21ErrorBridge.lean:178-194`, needs
   `IsUnit a` — junk `a⁻¹` for non-units is meaningless). Converting
   both factors (i.e. writing `χ(a_p)·T_p(χ̄)` or `χ(a_p)T_p(χ)`)
   is **not** termwise valid: `Σ_χχ(a)χ(q) = φ·1{a⁻¹=q}` counts the
   class `a⁻¹`, silently the wrong hit class. Sum-level equality of
   the fully-conjugated form holds only after reindexing `χ↦χ̄` and
   using reality of the total — do not build proofs on it.
2. **`erase 1` is load-bearing.** Summing over *all* `χ` gives
   `φ_p⁻¹Σ_χχ(a_p⁻¹)T_p(χ) = ν_p` exactly, not `ν_p − main_p`
   (the `χ=1` term is `ω_p`). Dropping `erase` breaks T2/T3.
3. **Admissibility is a hypothesis, not decoration.** T1 is false/
   junk for non-admissible `p` (`discLogFour` is `Classical.choose`
   junk `0` off the existence case; `a_p` need not be a unit;
   `d_p = 0` instances lurk at small `p`). State T1 only under
   `p ∈ admissibleFourPrimes k` / `admissibleTwoPrimes k`; discharge
   in T2 via `mem_admLe*_iff`. `NeZero (ordFour p)` instance from
   `ordFour_pos_of_mem_admFour`.
4. **`open Classical` for `erase`.** `Finset.univ.erase` needs
   `DecidableEq (DirichletCharacter ℂ (ordFour p))`; without it,
   elaboration of D1/T1 fails (`synthInstanceFailed`, hit in S2
   scratch). Repo modules get it from namespace-level
   `open Classical` (`Phase24AvgChar.lean:32`) — keep new defs
   inside that namespace/open.
5. **Iff proof shape.** `isLittleO_iff` + T2 + `Complex.norm_real`
   twice; no `Main → ∞`, no `mainFour_nonneg` rewrite needed
   (unlike SignedEquid derivations). Do not route through
   `isLittleO_iff_tendsto` (side condition at `Main X = 0`).
6. **Direction conventions.** Repo T2 is `cast = AvgCharSum`, T3 is
   `HTAD ↔ AvgCharHyp`; chains use `.mpr` (`:365,375`). Keep
   consistent when adding T4-style corollaries.
7. **Base-2 level.** `ordTwo p ≤ p − 1`, not `(p−1)/2` (§1.3) —
   relevant only to analytic statements quoting `d_p ≤ X/2`.

## 5. Verdict and red-team checklist

**Verdict: [AVGCHAR ≡ HT-AD]** — definitionally the same first-moment
cancellation (proved iff, §1.2; Lean T3), and a **strictly weaker
input form than `err = o(main)`** (§2.2 countermodel; in-situ the
`err` premise is heuristically false). AvgCharHyp is **open**;
§2.3–2.4 show no pointwise/absolute/L² majorant at natural scale and
no standard large-sieve/BV form (§3: absent from Mathlib) can supply
it — the missing theorem is the signed double-sum cancellation
itself.

Checklist for the lead's final sign-off on `Phase24AvgChar.lean`:

1. D2's right side is `(fun X => ((mainFour k X : ℝ) : ℂ))` — cast
   of the sum, not `AvgCharSum`-side casts of `mainTermFour`.
2. T1 quantified over admissible `p` only; `χ(a_p⁻¹)` with `⁻¹` in
   `ZMod (ordFour p)`; `erase 1` present everywhere.
3. Optional: delete dead `hS_le` blocks in T1 proofs; add T4
   corollaries with "premise heuristically false" docstrings.
4. `lake build` exit 0, zero `sorry` warnings, `#print axioms` on
   every new theorem (standard three only) — per `AGENTS.md` §3–4.
   (S2 ran scratch `lake env lean` only; see Appendix A. The tree's
   `research/phase24/computational/axiom_audit_phase24.txt:706-711`
   already lists standard axioms for the two iffs/chains as read.)

## Appendix A. Scratch Lean verification (S2, temp files, exit 0)

Commands (Windows, repo root):
`lake env lean C:\Users\davea\AppData\Local\Temp\opencode\avgchar_generic.lean`
→ `EXIT:0`, no diagnostics;
`lake env lean C:\Users\davea\AppData\Local\Temp\opencode\avgchar_project.lean`
→ `EXIT:0`, two linter warnings (`haveI`→`have` suggestion at the
`NeZero` instance; unused `simp` arg `mul_comm` copied from
Phase 23's proof line). No `lake build`; scratch files are outside
the repo and are not deliverables.

### A.1 Generic norm transfer + pair cancellation

```lean
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Complex.Basic
open Filter Asymptotics

theorem htad_iff_avgchar_generic {nn mm : ℕ → ℝ} {avg : ℕ → ℂ}
    (hid : ∀ X, avg X = ((nn X - mm X : ℝ) : ℂ)) :
    IsLittleO atTop avg (fun X => ((mm X : ℝ) : ℂ)) ↔
      IsLittleO atTop (fun X => nn X - mm X) mm := by
  rw [Asymptotics.isLittleO_iff, Asymptotics.isLittleO_iff]
  constructor
  · intro h c hc
    filter_upwards [h hc] with X hX
    rw [hid X, Complex.norm_real, Complex.norm_real] at hX
    exact hX
  · intro h c hc
    filter_upwards [h hc] with X hX
    rw [hid X, Complex.norm_real, Complex.norm_real]
    exact hX

-- §2.2 pair-cancellation pattern: Σ_{i<2n} (−1)^i = 0.
example : ∀ n : ℕ, ∑ i ∈ Finset.range (2 * n), (if Even i then (1 : ℤ) else -1) = 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [show Even (2 * n) from ⟨n, by ring⟩,
      show ¬ Even (2 * n + 1) from fun h => by obtain ⟨m, hm⟩ := h; omega]
```

### A.2 Project-shaped replica (suffix `S`; base 4 in full, base 2 conditional)

```lean
import ProofGen.Erdos479.Phase23HTAD
open Filter Asymptotics ProofGen.Erdos479
open Classical   -- REQUIRED for Finset.univ.erase DecidableEq (see §4 pitfall 4)

noncomputable def avgCharSumFourS (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, (Nat.totient (ordFour p) : ℂ)⁻¹ *
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
      χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ

def AvgCharHypFourS (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (avgCharSumFourS k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

-- Per-prime identity: Phase23HTAD abs_nuFour_sub_mainTermFour_le_errFour
-- proof body truncated at its internal hdiffC (no hS_le/norm steps):
theorem cast_nuFour_sub_mainTermFour_eq_avgCharTerm {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ) =
      (Nat.totient (ordFour p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ := by
  -- … orthogonality horth, hfilter, hsum_id, hsplit/hmainχ, hnu_eq,
  -- hcast_main (simp [mainTermFour]) as in Phase23HTAD:46-141 …
  push_cast
  rw [hnu_eq, hcast_main]
  ring

theorem avgCharSumFourS_eq_cast (k : ℤ) (X : ℕ) :
    avgCharSumFourS k X = ((nuSumFour k X - mainFour k X : ℝ) : ℂ) := by
  have hcast : ((nuSumFour k X - mainFour k X : ℝ) : ℂ)
      = ∑ p ∈ admLeFour k X, (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ) := by
    have hR : nuSumFour k X - mainFour k X
        = ∑ p ∈ admLeFour k X, ((nuFour k p : ℝ) - mainTermFour k p) := by
      unfold nuSumFour mainFour
      rw [Finset.sum_sub_distrib]
    rw [hR]; push_cast; rfl
  rw [hcast]; unfold avgCharSumFourS
  apply Finset.sum_congr rfl
  intro p hp
  exact (cast_nuFour_sub_mainTermFour_eq_avgCharTerm
    (mem_admLeFour_iff.mp hp).2).symm

theorem avgCharHypFourS_iff_htadFour (k : ℤ) :
    AvgCharHypFourS k ↔ HTADFour k := by
  unfold AvgCharHypFourS HTADFour
  rw [Asymptotics.isLittleO_iff, Asymptotics.isLittleO_iff]
  constructor
  · intro h c hc
    filter_upwards [h hc] with X hX
    rw [avgCharSumFourS_eq_cast k X, Complex.norm_real, Complex.norm_real] at hX
    exact hX
  · intro h c hc
    filter_upwards [h hc] with X hX
    rw [avgCharSumFourS_eq_cast k X, Complex.norm_real, Complex.norm_real]
    exact hX

theorem avgCharHypFourS_of_isLittleO_err {k : ℤ}
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour k) (mainFour k)) :
    AvgCharHypFourS k :=
  (avgCharHypFourS_iff_htadFour k).mpr (HTADFour_of_isLittleO_err herr)
-- avgCharSumTwoS/AvgCharHypTwoS + summed/iff: same proofs with Two names;
-- per-prime Two identity taken as hypothesis (identical proof modulo names).
```

## Appendix B. Sources

- Definitions: `Phase15HDBridge.lean:44-95,130-170,421-450`;
  `Phase16HDBridgeTwo.lean:180-215,250` (Two analogues).
- HT-AD + extracted per-prime bound + `err=o⇒HT-AD`:
  `Phase23HTAD.lean:33-162,304-311,383-401`.
- Parseval/`hconj` patterns: `Phase21ErrorBridge.lean:167-194,217-266`.
- Poisson heuristic, variance insufficiency, HT-AD statement (5):
  `research/phase22/PHASE22_SIGNED_THEORY.md` §6.3–6.5, §7.
- `Main`/`S(X)` growth fits: `research/phase17/PHASE17_FINAL_REPORT.md:50`,
  `research/phase22/PHASE22_NUSUM_GROWTH.md:161-179,199-206`.
- Mathlib: `NumberTheory/DirichletCharacter/Orthogonality.lean:42-86`,
  `DirichletCharacter/Bounds.lean:35-48`,
  `Analysis/Asymptotics/Defs.lean:185`, `Analysis/Complex/Norm.lean:107`,
  `NumberTheory/SelbergSieve.lean:77`,
  `NumberTheory/LSeries/Nonvanishing.lean:460`.
- Lead's formalization as read: `Phase24AvgChar.lean` (full file).

*End of audit.*
