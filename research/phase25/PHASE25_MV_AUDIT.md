# Phase 25 (S2) — Mean-Value Hypothesis Design Audit for Erdős Problem 479

**Scope.** Design the explicit averaged "mean-value" hypothesis
`MVHypFour` at double-sum level over pairs `(p, q)`, prove on paper that
`MVHypFour ⟺ AvgCharHypFour` (Phase 24) by finite-sum rearrangement
only, compare with classical mean-value theorems (large sieve,
Bombieri–Vinogradov), state the minimal mean-value-type theorem that
would suffice and its plausibility, give a strength verdict and honest
labeling recommendation, and re-grep Mathlib for the relevant API.

**Deliverable.** This file only. No Lean file was edited and no
`lake build` was run by S2. One scratch file under
`C:\Users\davea\AppData\Local\Temp\opencode\phase25_mv_audit_scratch.lean`
was compiled with `lake env lean` (exit 0; one `haveI` linter warning;
Appendix A). Per `AGENTS.md` §3–4 the lead must still `lake build` +
`#print axioms` after final edits; this audit claims no repo theorem.

**Tree concordance.** As read during this audit, the working tree
already contains `ProofGen/Erdos479/Phase25MV.lean` implementing
exactly the design recommended below (`AvgCharDoubleSumFour`,
`MVHypFour`, per-prime rearrangement, summed rearrangement,
`MVHypFour_iff_AvgCharHypFour`, complete chains; imported by
`ProofGen.lean:86`). §1–§2 are therefore both the design and an audit
of that file. Its module docstring (`Phase25MV.lean:21-27`) already
carries the honest labeling recommended in §5.

**Labels.** `[PROVED-LEAN]` = kernel-checked in this project;
`[PROVED]` = paper derivation written out here;
`[SCRATCH]` = compiled by S2 in a temp file (Appendix A), not in repo;
`[AUDIT]` = grep/read of repo or `.lake/packages/mathlib`;
`[HEURISTIC]` = random-model/fitted scale reasoning, not a theorem;
`[OPEN]` = not settled.

## 0. Executive verdict

| # | Claim | Verdict |
|---|---|---|
| 1 | `MVHypFour ⟺ AvgCharHypFour`, by expanding `T_p(χ)` and swapping the finite `χ`- and `q`-sums at each fixed `p` | **True** `[PROVED]` §2; `[PROVED-LEAN]` as read in `Phase25MV.lean:60-164`. No analysis, no admissibility, no `Main → ∞` needed for the rearrangement itself |
| 2 | `MVHypFour` is genuinely weaker than `AvgCharHypFour` as analytic input | **False.** It is the *identical* signed first-moment sum, reordered. Derivation = rearrangement; 100% of the analytic content remains inside `MVHypFour` (§5) |
| 3 | Classical large-sieve / mean-value / Bombieri–Vinogradov theorems imply `MVHypFour` | **False shape-match** (§3): (i) modulus `d_p` varies with the outer index `p`; (ii) coefficients are supported on `q ∣ 4^p − k`, depending on `p` (no fixed sequence `a_q`), with exponential length `~4^p`; (iii) needed conclusion is a *signed first moment*, classical results control *second moments / absolute errors* |
| 4 | A second-moment (L²) strengthening with `p`-dependent coefficients would suffice and is plausible | Sufficient only at a strength **below the Parseval diagonal**, hence heuristically **false** (§4.2–4.3). Do not formalize it as a target theorem |
| 5 | Minimal sufficient input | `MVHypFour` itself — the signed double sum, with all absolutes kept *outside* every sum. Any absolute value placed inside (over `χ`, over `p`, or over `(e,χ)`) gives a strictly stronger statement, heuristically false at natural scale (§4.1) |
| 6 | Large sieve / BV / Dirichlet-polynomial mean-value API in Mathlib | **Absent** `[AUDIT]` §6: 0 hits on all patterns searched |

**Verdict: [MVHyp ≡ AvgCharHyp ≡ HT-AD].** The double-sum form is a
useful normal form for *naming* the missing cancellation (summation
over triples `(p, q, χ)`), and a dangerous name if read as progress:
no analytic weakening has occurred.

## 1. The hypothesis, designed precisely

### 1.1 Notation and primitives (base 4)

For fixed `k : ℤ` (all statements below are for each fixed `k`; no
uniformity in `k`, and no parity/nonvanishing assumption on `k` is
used for `MVHypFour` itself):

| Object | Lean name | Definition / characterizing property |
|---|---|---|
| Admissible primes `≤ X` | `admLeFour k X` | `(Icc 0 X).filter (admFourBool k ·)` (`Phase15HDBridge.lean:44-45`); `p ∈ admLeFour k X ↔ p ≤ X ∧ p ∈ admissibleFourPrimes k` (`:108-110`) |
| Modulus | `d_p = ordFour p` | `orderOf (4 : ZMod p)` (`:48`); for admissible `p`, `0 < d_p` (`:130-131`) and `d_p ≤ (p−1)/2` (`:441-450`) |
| Target class | `a_p` | `((discLogFour k p : ℕ) : ZMod d_p)`, with `4^{a_p} ≡ k (mod p)` (`discLogFour_spec`, `:118-119`); a unit mod `d_p` for admissible `p` (`discLogFour_coprime`, `:143-147`) |
| Divisor support | `ℬ_p = bigPrimeDivsFour k p` | prime divisors `q` of `4^p − k` with `q > p`, `q ∤ d_p` (`:57-58`); iff form `q.Prime ∧ p < q ∧ ¬ q ∣ d_p ∧ (q:ℤ) ∣ 4^p − k` (under `4^p − k ≠ 0`) (`:149-152`). Every `q ∈ ℬ_p` is a unit mod `d_p` (`isUnit_cast_of_mem_bigPrimeDivsFour`, `:161-167`) |
| Character sum | `T_p(χ) = charSumFour k p χ` | `Σ_{q∈ℬ_p} χ(q mod d_p)` (`:71-73`) |
| Main term | `Main(X) = mainFour k X` | `Σ_{p∈admLeFour k X} ω_p/φ(d_p)`, `ω_p = |ℬ_p|` (`:76-87`); `φ_p := Nat.totient d_p` |

### 1.2 Exact statement of MVHypFour

The double-sum (in fact triple-sum) form, Lean-shaped exactly as
formalized (`Phase25MV.lean:37-53`):

```lean
noncomputable def AvgCharDoubleSumFour (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, ∑ q ∈ bigPrimeDivsFour k p,
    (Nat.totient (ordFour p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p))

def MVHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (AvgCharDoubleSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))
```

Unfolded quantifiers, for the record:

```
MVHypFour k  :⇔  ∀ ε > 0, ∀ᶠ X in atTop,
                   ‖ Σ_{p ∈ admLeFour k X} Σ_{q ∈ ℬ_p}
                       φ_p⁻¹ Σ_{χ ≠ 1 (mod d_p)} χ(a_p⁻¹)·χ(q) ‖_ℂ
                     ≤ ε · ‖((Main(X) : ℝ) : ℂ)‖_ℂ
```

- Outer index: `p ∈ admLeFour k X` (finite, depends on `X`).
- Middle index: `q ∈ bigPrimeDivsFour k p` (depends on `p`; this is
  where the `p`-dependence of the support lives).
- Inner index: `χ ∈ univ.erase (1 : DirichletCharacter ℂ d_p)` —
  all Dirichlet characters mod `d_p` except the principal character.
  The type itself depends on `p`.
- Weights: `φ_p⁻¹` (real, pulled to `ℂ`) times the unit-modulus phase
  `χ(a_p⁻¹)` times `χ(q)`. For admissible `p` and `q ∈ ℬ_p` both
  character values have norm `1` (units; `DirichletCharacter.unit_norm_eq_one`,
  Mathlib `Bounds.lean:35`), so each triple term has modulus exactly
  `φ_p⁻¹`.
- Normalization: little-o against `Main(X)` cast to `ℂ`, as `X → ∞`
  over `ℕ`. No side condition at `Main(X) = 0` (norm form of
  `IsLittleO`; cf. Phase 24 audit §1.2).

Equivalent orderings of the *same* finite sum (used in §3–§4;
all equalities are per fixed `X`, proved by the rearrangements of §2
plus finite regrouping by `e = d_p`):

```
(a) Σ_p Σ_{q∈ℬ_p} φ_p⁻¹ Σ_{χ≠1 mod d_p} χ(a_p⁻¹)χ(q)      [double-sum form]
(b) Σ_p φ_p⁻¹ Σ_{χ≠1 mod d_p} χ(a_p⁻¹) T_p(χ)             [AvgChar form]
(c) Σ_{e} Σ_{χ≠1 mod e} Σ_{p : d_p = e} φ(e)⁻¹ χ(a_p⁻¹) T_p(χ)   [grouped by modulus]
```

In (c), `e` ranges over values taken by `d_p` for `p ∈ admLeFour k X`,
in particular `e ≤ (X−1)/2` (base 4, `Phase15HDBridge.lean:450`).

### 1.3 Sanity check: summing χ first collapses to ν − main

For admissible `p` and `q ∈ ℬ_p`, orthogonality
(`DirichletCharacter.sum_char_inv_mul_char_eq ℂ`,
`Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:82`)
minus the `χ = 1` term (which is `1`, both arguments units) gives
`[PROVED]`, `[SCRATCH]` (App. A):

```
Σ_{χ≠1 mod d_p} χ(a_p⁻¹)χ(q) = φ_p − 1   if q ≡ a_p (mod d_p)   (a "hit")
                             = −1        otherwise               (a "miss")
```

Hence termwise in `(p,q)` the summand of (a) is `(φ_p−1)/φ_p` on hits
and `−1/φ_p` on misses, and (a) telescopes to
`Σ_p (ν_p − ω_p/φ_p) = νSum − Main` — the Phase 24 summed identity.
This is the expected circle: the double sum is exactly one expansion
step before orthogonality collapses it back. No cancellation has been
created or destroyed; the χ-sum is where the difficulty is stored.

## 2. Equivalence proof on paper: MVHypFour ⟺ AvgCharHypFour

**Theorem.** For every `k` and every `X`,
`AvgCharDoubleSumFour k X = AvgCharSumFour k X`. Consequently
`MVHypFour k ↔ AvgCharHypFour k`, and (Phase 24)
`MVHypFour k ↔ HTADFour k`.

*Proof (finite rearrangement only).* Fix `p`. Unfold
`T_p(χ) = Σ_{q∈ℬ_p} χ(q)` (`charSumFour`, `Phase15HDBridge.lean:71-73`).
Then, with all sums finite:

```
φ_p⁻¹ Σ_{χ≠1} χ(a_p⁻¹)·T_p(χ)
  = φ_p⁻¹ Σ_{χ≠1} Σ_{q∈ℬ_p} χ(a_p⁻¹)χ(q)     [Finset.mul_sum: χ(a⁻¹)·Σ_q = Σ_q χ(a⁻¹)·χ(q)]
  = φ_p⁻¹ Σ_{q∈ℬ_p} Σ_{χ≠1} χ(a_p⁻¹)χ(q)     [Finset.sum_comm over the two finite index sets]
  = Σ_{q∈ℬ_p} φ_p⁻¹ Σ_{χ≠1} χ(a_p⁻¹)χ(q)     [Finset.mul_sum, symmetric]
```

This is `avgCharSumFour_per_prime` (`Phase25MV.lean:60-97`:
`Finset.mul_sum` at steps 1 and 3, `Finset.sum_comm` at step 2).
Sum over `p ∈ admLeFour k X` by `Finset.sum_congr` to get the summed
identity (`AvgCharSumFour_eq_double`, `Phase25MV.lean:138-142`).
Then `AvgCharSumFour k = AvgCharDoubleSumFour k` as functions
(`funext`), so the two `IsLittleO` statements are *identical* after
one rewrite (`MVHypFour_iff_AvgCharHypFour`, `Phase25MV.lean:150-156`).
Composing with `HTADFour_iff_AvgCharHypFour`
(`Phase24AvgChar.lean:330-342`) gives `MVHypFour ⟺ HTADFour`. ∎

Remarks that matter for formalization and for honest reporting:

1. **The rearrangement needs no admissibility.** The per-prime
   identity is stated for *all* `k, p` (`Phase25MV.lean:61`): off
   admissibility both sides are the same junk finite sums, and
   `Finset.mul_sum`/`sum_comm` do not care. Admissibility enters only
   when `AvgCharSumFour` is identified with `νSum − Main`
   (Phase 24). Do not add `hp` hypotheses to the rearrangement lemmas.
2. **No global `p ↔ χ` or `p ↔ q` swap is possible or needed.**
   `χ` ranges over a `p`-dependent type and `q` over a `p`-dependent
   finset; `Finset.sum_comm` is applied only *inside* fixed `p`,
   between `univ.erase 1` (characters mod `d_p`) and `ℬ_p`. The
   outer `p`-sum is untouched. (A single sum over the dependent
   sigma-type of triples `(p, q, χ)` would be the same statement.)
3. **No limit is taken anywhere.** The equality is pointwise in
   `X`; the iff is congruence of `IsLittleO` inputs. In particular
   the proof uses no `Main → ∞`, no positivity, no choice of
   subsequence. The analytic difficulty is entirely inside the
   hypothesis being rewritten, both before and after.
4. **`erase 1` is load-bearing in both forms.** Including `χ = 1`
   changes the sum from `ν_p − main_p` to `ν_p` per prime
   (the `χ=1` term is `ω_p`; `charSumFour_one`,
   `Phase15HDBridge.lean:170-176`).
5. Keep the summand as the product `χ(a_p⁻¹)·χ(q)`; do *not* merge
   into `χ(a_p⁻¹·q)` (extra unit side-conditions for zero benefit)
   and never replace `χ(a_p⁻¹)` by `χ(a_p)` (wrong hit class;
   Phase 24 audit §4 pitfall 1).

## 3. Why classical mean-value theorems do not apply

### 3.1 The classical shapes (external, schematic)

Large sieve (standard form, up to primitive/all-characters and log
variants). For *fixed* complex coefficients `a_n`, length `N`, modulus
range `Q`:

```
Σ_{m ≤ Q} Σ_{χ (mod m)} | Σ_{n ≤ N} a_n χ(n) |²  ≪  (N + Q²) · Σ_{n ≤ N} |a_n|²     (LS)
```

Bombieri–Vinogradov (schematic): for the *fixed* sequence
`1{n prime ≤ X}`,

```
Σ_{m ≤ X^{1/2}/(log X)^B}  max_{(a,m)=1} | θ(X; m, a) − X/φ(m) |  ≪  X/(log X)^A     (BV)
```

i.e. an average over moduli `m` of absolute AP errors, for one fixed
sequence, at level `Q ≈ X^{1/2}`, length `N = X`. Mean-value theorems
for Dirichlet polynomials
(`∫ |Σ_{n≤N} a_n n^{it}|² dt ≪ (T+N) Σ|a_n|²`, etc.) share the same
architecture: **one fixed coefficient sequence**, averaged in `L²`
over the dual variable.

### 3.2 The three obstructions

**(i) The modulus varies with `p` — there is no fixed `(m, χ)` family.**
In (LS) the pairs `(m, χ)` range independently of the coefficients.
Here the modulus is `d_p`, a function of the outer summation index
`p`, and the character sum is over `χ mod d_p` with the `p`-dependent
twist `χ(a_p⁻¹)`. Grouping by `e = d_p` (form (c) of §1.2) does not
restore independence: within the group `e`, both the twist `a_p` and
the support `ℬ_p` still vary with `p`. Writing the grouped inner sum
as a character sum over residues `r mod e`,

```
V_{e,χ} := Σ_{p : d_p = e} χ(a_p⁻¹) T_p(χ) = Σ_{r (mod e)} N_{e,r} χ(r),
N_{e,r} := #{(p,q) : d_p = e, q ∈ ℬ_p, a_p⁻¹ q ≡ r (mod e)},
```

the coefficient `N_{e,r}` depends on the modulus `e` itself (through
the condition `d_p = e`) and on `X`. (LS) requires `N_{e,r} = a_r`
independent of `e`. There is no reindexing that achieves this,
because `e`, `a_p`, and `ℬ_p` are all determined by the same prime `p`.

**(ii) The coefficients depend on `p` — no fixed sequence `a_q`.**
The coefficient of `χ(q)` in `T_p(χ)` is
`a_{p,q} = 1{q prime, q > p, q ∤ d_p, q ∣ 4^p − k}` — a function of
the pair `(p, q)`, not of `q` alone. Two quantitative consequences:

- *Exponential length.* `q ∈ ℬ_p` divides `4^p − k`, so the support
  lies in `q ≤ ~4^p`; with `p ≤ X` the length parameter forced on
  any formal application is up to `N ~ 4^X` (no sub-exponential
  bound on the support is available). Even formally inserting this
  into (LS) gives a factor `(N + Q²)` with `N = 4^X`, `Q ~ X/2`,
  against a target `Main(X)²` of polyloglog scale (Phase 24 §2.3
  heuristic fits). The bound is vacuous by ~`4^X`.
- *Dual modulus far beyond BV level.* Reindexing by `q` instead:
  for prime `q`, `q ∣ 4^p − k ⇔ 4^p ≡ k (mod q) ⇔`
  (`4^α ≡ k (mod q)` for some `α < ord_q(4)`, and
  `p ≡ α (mod ord_q(4))`) `[PROVED]` (elementary: `4^p mod q`
  depends only on `p mod ord_q(4)`). So in the `p`-aspect the
  "modulus" is `ord_q(4)`, which ranges up to `q − 1 ~ 4^X` —
  not `≤ X^{1/2}` as BV requires — and the averaging set is the
  admissible primes `P_k`, not all primes. BV's architecture
  (fixed sequence of length `X`, moduli `≤ X^{1/2}`) has the roles
  exactly reversed and the levels off by an exponential.

**(iii) Second moment vs signed first moment.** (LS) controls a sum
of *squares* `|·|²`; (BV) controls sums of *absolute* errors. The
needed statement is a signed first moment: no absolute value appears
anywhere in (a)/(b)/(c). An `L²` bound at natural scale cannot imply
it: abstract data `dev_p ≡ −main_p` (i.e. `ν_p = 0` for all `p`,
total failure) satisfies `Σ_p dev_p² ≤ (max_p main_p)·Main ≍ Main`
at Poisson scale `[PROVED]`, abstractly — an `L²` bound of natural
size is compatible with complete failure of (c). Passing from `L²`
to the signed `L¹` statement by Cauchy–Schwarz over the
`Σ_p (φ_p − 1)` pairs `(p, χ)` costs a factor
`√(Σ_{p,χ} φ_p⁻¹) ≈ √π_{P_k}(X)`, and the resulting required `L²`
bound is below the Parseval diagonal — see §4.2. The phases
`χ(a_p⁻¹)` are precisely what the square discards.

Summary table:

| Axis | Classical (LS/BV) | Here (`MVHypFour`) |
|---|---|---|
| Modulus | `m ≤ Q` independent of coefficients | `e = d_p`, determined by outer index `p` |
| Coefficients | fixed `a_n`, `n ≤ N` | `a_{p,q} = 1{q ∈ ℬ_p}`, depends on `p`; `N ~ 4^p` |
| Twist | none (or fixed) | `χ(a_p⁻¹)`, `a_p` depends on `p` |
| Moment | `L²` (LS), `L¹` of absolutes (BV) | signed `L¹` (first moment), no absolutes |
| Level/length | `Q ≤ X^{1/2}`, `N = X` (BV); `N + Q²` (LS) | `Q ~ X/2` with `e`-dependent coefficients; dual `ord_q(4)` up to `4^X`, length `4^X` |

## 4. The minimal mean-value-type theorem that would suffice

### 4.1 The exact minimal statement is MVHypFour itself

`MVHypFour` is the weakest statement of this shape that closes the
chain, tautologically: it is `HTADFour` rewritten (§2), and §1.3
shows the χ-summed form collapses back to `ν − main`. Every
strengthening obtained by inserting an absolute value — over `χ`
at fixed `p` (this is `errSumFour = o(Main)`, Phase 23), over `p`
at fixed `(e,χ)` (§4.3), or over all indices — is strictly stronger
and, by the Phase 24 §2.2–2.3 analysis, heuristically false:
Parseval gives `err_p ≳ √(main_p − main_p²)`
(`sqrt_mainTermFour_sub_sq_le_errFour`,
`Phase21ErrorBridge.lean:167-170` `[PROVED-LEAN]`), so
`err_p ≫ main_p` typically and `errSum/Main → ∞`-type behaviour is
expected, while `MVHypFour` is heuristically true at Poisson scale
`√Main(X) = o(Main(X))`. *Where the absolutes sit is the whole
content:* signed cancellation across `χ` (gain `~√φ_p` per prime)
and across `p` (gain `~√π_{P_k}(X)`) must both survive inside the
sum (Phase 24 §2.3).

### 4.2 The L²-per-`p` version: sufficient only below the diagonal

For completeness, here is the precise `L²` statement that *would*
suffice via Cauchy–Schwarz, and why it should not be adopted.
Define (real-valued, `X`-dependent)

```
A₁(X) := Σ_{p∈admLe} Σ_{χ≠1} φ_p⁻¹        = Σ_p (φ_p−1)/φ_p
B₁(X) := Σ_{p∈admLe} Σ_{χ≠1} φ_p⁻¹ ‖T_p(χ)‖²
```

Cauchy–Schwarz over the finite index set of pairs `(p, χ)`, writing
each summand as `φ_p^{-1/2} · (φ_p^{-1/2} χ(a_p⁻¹) T_p(χ))`
(`‖χ(a_p⁻¹)‖ = 1`), gives `[PROVED]` (paper CS):

```
‖AvgCharDoubleSumFour k X‖² ≤ A₁(X) · B₁(X).
```

So the `L²` hypothesis

```
(MV-L2-per-p)   A₁(X)·B₁(X) = o( Main(X)² )     i.e.  B₁ = o( Main²/A₁ )
```

would imply `MVHypFour`. But Parseval (`hParsevalC`/`hS2`,
`Phase21ErrorBridge.lean:215-281` `[PROVED-LEAN]` pattern) gives,
per admissible `p`, unconditionally,

```
Σ_{χ≠1} ‖T_p(χ)‖² ≥ φ_p·ω_p − ω_p²,
B₁(X) ≥ Σ_p (ω_p − ω_p²/φ_p) = Σ_p ω_p(1 − main_p).
```

On primes with `main_p ≤ 1/2` the summand is `≥ ω_p/2 ≥ main_p/2`.
Under the Phase 24 §2.3 heuristic scales
(`π_{P_k}(X) ≍ c_k X/log X`, `Main(X)` polyloglogarithmic,
`main_p ≪ 1` typically, `A₁(X) ≍ π_{P_k}(X)`), this forces
`B₁(X) ≳ Main(X)/2`, hence
`A₁B₁ ≳ π_{P_k}(X)·Main(X)/2 ≫ Main(X)²`: the required bound
`B₁ = o(Main²/A₁)` is **below the diagonal size** `[HEURISTIC]`
comparison; the diagonal inequality itself is `[PROVED-LEAN]`.
Conclusion: (MV-L2-per-p) is heuristically *false*. Formalizing it
as a hypothesis would not be "assuming a mean-value theorem"; it
would be assuming a false strengthening, and the implication chain
through it would be useless. The same applies *a fortiori* to the
per-`p` `L¹` version, which is exactly the heuristically false
`err = o(main)`.

### 4.3 Grouped-by-modulus L²/L¹ versions: same obstruction

With `V_{e,χ}`, `N_e = Σ_{p:d_p=e} ω_p` as in §3.2(i), form (c) is
`Σ_e φ(e)⁻¹ Σ_{χ≠1} V_{e,χ}`. The grouped absolute versions

```
(L¹-grp)  Σ_e φ(e)⁻¹ Σ_{χ≠1} |V_{e,χ}| = o(Main)      ⟹ MVHyp (triangle over (e,χ))
(L²-grp)  (Σ_e (φ(e)−1)/φ(e)) · (Σ_e φ(e)⁻¹ Σ_{χ≠1} |V_{e,χ}|²) = o(Main²)  ⟹ MVHyp (CS)
```

would each suffice, but both are strictly stronger than `MVHyp`
(they discard cancellation across `(e,χ)`). Parseval over
`χ mod e` for the multiset `N_{e,r}` gives `[PROVED]`

```
Σ_χ |V_{e,χ}|² = φ(e) Σ_r N_{e,r}² ≥ φ(e)·N_e,
Σ_{χ≠1} |V_{e,χ}|² ≥ φ(e)·N_e − N_e²       (subtract |V_{e,1}|² = N_e²),
```

so `Σ_e φ(e)⁻¹ Σ_{χ≠1}|V_{e,χ}|² ≥ Σ_e (N_e − N_e²/φ(e))` — at
heuristic scale `≍ Σ_p ω_p` wherever `N_e ≪ φ(e)`, again far above
what (L²-grp) requires; and (L¹-grp) at heuristic scale
`Σ_e √N_e ≫ Main`. Both are `[HEURISTIC]`-false as stated targets.
(These are not unconditional disproofs for the actual sequences —
the actual asymptotics are open — but they are below/at natural
diagonal scale, so no known or plausible mean-value theorem has
this shape.)

### 4.4 What a genuinely sufficient new theorem must look like

A theorem that would suffice and is not already known-false at
natural scale must simultaneously:

1. sum over `p ∈ admLeFour k X` with **signed** terms kept inside
   every absolute value (no `|·|` between `Σ_p`, `Σ_χ`, `Σ_q`);
2. allow the modulus `d_p`, twist `a_p`, and support
   `ℬ_p = {q prime > p : q ∤ d_p, q ∣ 4^p − k}` all to depend on `p`;
3. handle length `q ≤ ~4^p` with target accuracy `o(Main(X))`,
   `Main` polyloglog-scale — i.e. relative error far below the
   diagonal `Σ_p ω_p`.

That is a bespoke bilinear/exponential-sum problem over the
incidence relation `4^p ≡ k (mod q)`, not a corollary of (LS)/(BV):
in BV the sequence is fixed and only the modulus is averaged; here
the sequence itself is defined by the averaging variable. The
proof architecture of BV (Vaughan identity, Type I/II sums for a
fixed supported sequence) does not transfer, because the support
`q ∣ 4^p − k` couples the two variables in the exponent. State it
honestly as: *the minimal sufficient input is the signed first
moment (MVHypFour) itself; no classical mean-value theorem is
known, in Mathlib or externally in standard form, with the
`p`-dependent support/modulus/twist and signed first-moment
conclusion simultaneous.* `[OPEN]`

## 5. Verdict and honest labeling

**Verdict.** `MVHypFour` is **not** genuinely weaker than
`AvgCharHypFour`. It is an identical repackaging at double-sum
level: same summands, same normalization, same `X → ∞` limit,
proved equal pointwise in `X` by `Finset.mul_sum` + `Finset.sum_comm`
at fixed `p` (§2). It *is* weaker — genuinely, with an abstract
countermodel separating the forms — than the absolute-error input
`err = o(main)` (Phase 24 §2.2), and weaker than every absolute
majorant in §4.2–4.3. But relative to `AvgCharHyp`/`HT-AD` the
strength change is exactly zero. The derivation is rearrangement;
the content is entirely in `MVHypFour` being assumed.

**Labeling recommendations for the lead** (the module docstring at
`Phase25MV.lean:21-27` already complies; keep it verbatim):

- **Say:** "`MVHypFour` is the double-sum (mean-value-*form*)
  rewriting of `AvgCharHypFour`: `Σ_p Σ_{q∈ℬ_p} φ(d_p)⁻¹
  Σ_{χ≠1} χ(a_p⁻¹)χ(q) = o(Main)`. The equivalence is a finite-sum
  rearrangement (`Finset.mul_sum`/`sum_comm` per prime) with no
  analytic content. `MVHypFour` retains all analytic difficulty of
  `HT-AD` and remains open. Standard mean-value theorems do not
  apply: moduli `d_p` vary with `p`, coefficients are supported on
  `q ∣ 4^p − k` (`p`-dependent, length `~4^p`), and the needed
  moment is signed first moment, not second."
- **Do not say:** "`MVHypFour` is a weaker hypothesis than
  `AvgCharHyp`"; "`MVHypFour` follows from / is supplied by the
  large sieve / Bombieri–Vinogradov / a mean-value theorem";
  "`MVHypFour` is proved by mean-value methods". The word
  "mean-value" in the name refers only to the *shape* (an average
  over moduli/characters), and every report should carry the
  one-line disclaimer above on first use.
- **Do not formalize** (MV-L2-per-p), (L¹-grp) or (L²-grp) of §4 as
  target hypotheses: formally sufficient, heuristically false
  (below the Parseval diagonal). If they are ever written down,
  label them "sufficient but heuristically false strengthening —
  not a route to `MVHypFour`".
- Naming `AvgCharDoubleSumFour` for the sum (as in tree) with
  `MVHypFour` for the hypothesis plus the docstring disclaimer is
  acceptable; `AvgDblCharHypFour` would be the maximally
  conservative name if a rename is ever wanted. No rename is
  required given the docstring.

## 6. Mathlib grep (fresh, this audit)

Searched `.lake/packages/mathlib/Mathlib` (case variants included):

| Sought API | Pattern | Result `[AUDIT]` |
|---|---|---|
| Large sieve inequality | `largeSieve`, `LargeSieve`, `large sieve`, `large_sieve` | **0 hits** — absent |
| Bombieri–Vinogradov | `Bombieri`, `Vinogradov` (case-insensitive combined sweep also 0) | **0 hits** — absent |
| Mean value for Dirichlet polynomials | `DirichletPolynomial`, `dirichletPolynomial`, `meanValue.*Dirichlet`, `Dirichlet.*MeanValue`, `mean.?value.*Dirichlet` (case-insensitive) | **0 hits** — absent (`meanValue` in `NumberTheory/`: 0 hits) |
| Pólya–Vinogradov | `PolyaVinogradov`, `Pólya`, `Vinogradov` | **0 hits** — absent |

Repo-wide (`ProofGen/`): the only hits for
`Bombieri|Vinogradov|large sieve` are the two doc comments
`Phase24AvgChar.lean:26` and `Phase25MV.lean:24` — no declarations.

Present but insufficient `[AUDIT]`:

- Finite orthogonality (already consumed): `DirichletCharacter.sum_char_inv_mul_char_eq` (`Orthogonality.lean:82`), `sum_characters_eq` (`:71`). Identity, no size control.
- Trivial character bound: `DirichletCharacter.unit_norm_eq_one` (`Bounds.lean:35`), `norm_le_one` (`:44`) — gives only `|T_p(χ)| ≤ ω_p`.
- Selberg sieve: `NumberTheory/SelbergSieve.lean:14-19` — upper-bound sieve framework with assumed remainder estimates; no character cancellation, no equidistribution lower bound, no `p`-dependent support of the §3.2(ii) type.

## 7. Concordance with the lead's formalization (as read)

`ProofGen/Erdos479/Phase25MV.lean`:

- `AvgCharDoubleSumFour` / `MVHypFour` (+Two): `:37-58` — exactly §1.2.
- `avgCharSumFour_per_prime` (+Two): `:60-136` — §2 rearrangement,
  correctly quantified over all `p` (no admissibility), proof by
  `Finset.mul_sum` ×2 and `Finset.sum_comm`.
- `AvgCharSumFour_eq_double` (+Two): `:138-148`.
- `MVHypFour_iff_AvgCharHypFour` (+Two): `:150-164` — `funext` +
  rewrite; no analytic input.
- Complete chains from `MVHypFour`: `:166-185`.
- Module docstring honest labeling: `:21-27` (see §5).
- Wired into `ProofGen.lean:86`; axiom prints registered at
  `erdos-479-research/formal/AxiomAudit.lean:550-559`, with results
  in `research/phase25/computational/axiom_audit_phase25.txt:718-722`
  showing only `[propext, Classical.choice, Quot.sound]` for
  `avgCharSumFour_per_prime`, `AvgCharSumFour_eq_double`,
  `MVHypFour_iff_AvgCharHypFour` (as read; S2 did not rerun
  `lake build`).

No discrepancies with §1–§2 design were found. S2 recommends no
change to the Lean statements; only report prose must observe §5.

## Appendix A. Scratch Lean verification (S2, temp file, exit 0)

Command (Windows, repo root):
`lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase25_mv_audit_scratch.lean`
→ `EXIT:0`, one linter warning (`haveI`→`have` suggestion, scratch
line 31). First run failed with exit 1 (`NeZero (ordFour p)` synth
failure at the orthogonality application); fixed by the repo pattern
`haveI : NeZero (ordFour p) := ⟨hdpos.ne'⟩` from
`ordFour_pos_of_mem_admFour hp` (`Phase24AvgChar.lean:42-43`) — a
real pitfall for any follow-up χ-collapse formalization. No
`lake build`; scratch file is outside the repo, not a deliverable.

Contents (gist): `#check`s of `AvgCharDoubleSumFour`, `MVHypFour`,
`avgCharSumFour_per_prime`, `AvgCharSumFour_eq_double`,
`MVHypFour_iff_AvgCharHypFour`, `HTADFour_iff_AvgCharHypFour`;
the examples
`AvgCharDoubleSumFour k X = AvgCharSumFour k X` and
`MVHypFour k ↔ HTADFour k` by `.symm`/`.trans` of the repo iffs;
and a standalone proof of the §1.3 χ-collapse
`Σ_{χ∈univ.erase 1} χ(a_p⁻¹)χ(q) = if a_p = q then φ_p−1 else −1`
for admissible `p`, `q ∈ ℬ_p`, via
`DirichletCharacter.sum_char_inv_mul_char_eq ℂ haunit _`,
`Finset.add_sum_erase`, and `MulChar.one_apply` at the two units
(`haunit` from `discLogFour_coprime hp`; `q`-unit from
`isUnit_cast_of_mem_bigPrimeDivsFour hq`,
`Phase15HDBridge.lean:161-167`), then case split on `a_p = q`.

## Appendix B. Sources

- Definitions: `Phase15HDBridge.lean:44-95` (`admLeFour`, `ordFour`,
  `discLogFour`, `bigPrimeDivsFour`, `charSumFour`, `mainFour`),
  `:108-110` (`mem_admLeFour_iff`), `:118-119` (`discLogFour_spec`),
  `:130-131` (`ordFour_pos`), `:143-167` (`discLogFour_coprime`,
  `mem_bigPrimeDivsFour_iff`, `isUnit_cast_of_mem_bigPrimeDivsFour`),
  `:170-176` (`charSumFour_one`), `:441-450` (`d_p ≤ (p−1)/2`).
- Phase 24: `Phase24AvgChar.lean:35-150` (per-prime identity),
  `:282-302` (`AvgCharSumFour`/`AvgCharHypFour`), `:330-342` (iff);
  `research/phase24/PHASE24_AVGCHAR_AUDIT.md` §1–§4 (equivalence,
  strength, sizes, L²/large-sieve shape mismatch).
- Phase 25 (lead, as read): `Phase25MV.lean:5-28` (docstring),
  `:37-164` (double sum, rearrangement, iff), `:166-185` (chains);
  `ProofGen.lean:86`; `axiom_audit_phase25.txt:718-722`.
- Parseval/diagonal: `Phase21ErrorBridge.lean:158-170`
  (`sqrt_mainTermFour_sub_sq_le_errFour`), `:196-281` (pair
  orthogonality, Parseval, diagonal).
- Mathlib: `NumberTheory/DirichletCharacter/Orthogonality.lean:71,82`,
  `DirichletCharacter/Bounds.lean:35,44`,
  `NumberTheory/SelbergSieve.lean:14-19`. Classical (LS)/(BV) shapes
  in §3.1 are the standard external forms, stated schematically;
  no Mathlib declaration exists (§6).

*End of audit.*
