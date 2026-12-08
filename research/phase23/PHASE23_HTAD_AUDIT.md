# Phase 23 (S3) — HT-AD Derivation Audit for Erdős Problem 479

**Scope.** Audit of the derivation chain around the Phase-22 sufficient
form HT-AD (averaged signed equidistribution):
`Σ_{p≤X} (ν_p − main_p) = o(Main(X))`, its implication to the Lean
signed hypothesis `ν ≥ Main/2` eventually, its relation to the Phase-21
absolute-error hypothesis `errSum = o(Main)`, the exact Lean
definitions/lemmas the lead should formalize, and whether anything in
Mathlib supplies HT-AD.

**Deliverable.** This file only. No Lean file in the repo was edited and
no `lake build` was run. Three scratch files under
`C:\Users\davea\AppData\Local\Temp\opencode\` were compiled with
`lake env lean <file>` (exit 0 each, no diagnostics); decisive snippets
are pasted in Appendix A. Those scratch checks verify the
*formalization patterns* in §3 against the current definitions; they are
not repo theorems and the lead must still `lake build` + `#print axioms`
after formalizing (per `AGENTS.md` §3–4).

**Labels.** `[PROVED-LEAN]` = already kernel-checked in this project;
`[PROVED]` = paper derivation written out here;
`[SCRATCH]` = compiled by S3 in a temp file (Appendix A), not in repo;
`[AUDIT]` = grep/read of repo or `.lake/packages/mathlib`;
`[HEURISTIC]` = random-model reasoning, not a theorem;
`[OPEN]` = not settled.

## 0. Executive verdict

| # | Claim | Verdict |
|---|---|---|
| 1 | HT-AD (`IsLittleO (νSum−Main) Main`) ⟹ `SignedEquidHyp` (`νSum ≥ Main/2` eventually), both tracks, given `Main ≥ 0` | **True** `[PROVED]`; in fact `Main ≥ 0` holds for *every* `X` unconditionally `[PROVED-LEAN]`, and no `Main → ∞` is needed for this step. The `c = 1/2` instance of `IsLittleO.bound` is the whole proof (§1; pattern `[SCRATCH]`-compiled project-shaped, App. A) |
| 2 | `liminf νSum/Main > 0` suffices (for `νSum → ∞`, given `Main → ∞`) | **True**, but only in the inequality form `∃δ>0` eventually `νSum ≥ δ·Main`; the weaker limsup form also suffices *given νSum monotone*. HT-AD is far stronger (ratio → 1). Ratio/liminf *definitions* are traps in Lean (division by `Main X = 0`, `Filter.liminf` junk values); define inequality forms if at all (§1.3) |
| 3 | `errSum = o(Main)` ⟹ HT-AD | **True** `[PROVED]`, by per-prime `\|ν_p − main_p\| ≤ err_p`, finite triangle inequality at each fixed `X`, then `IsBigO.trans_isLittleO`. No hidden issue (§2; squeeze `[SCRATCH]`-compiled) |
| 4 | HT-AD is strictly weaker than `errSum = o(Main)` | **True** as hypotheses: cancellation across `p` (and across characters) is exactly what the triangle inequality in (3) throws away. Abstract countermodel to the converse in §2.3. **Warning:** in the actual problem the `err` premise is heuristically *false* (Parseval, Phase 21), so (3) is a logical comparison, not a usable proof route to HT-AD |
| 5 | Per-prime `\|ν_p − main_p\| ≤ err_p` is available in Lean | **In proof bodies only, not as a named theorem.** `mainTermFour_sub_errFour_le` / `...Two...` state only the lower side; the stronger norm bound is proved internally (`hnormdiff`) and then half-discarded. Lead must extract it (§2.1) — a refactor of existing proofs, no new mathematics |
| 6 | HT-AD follows from Mathlib (averaged character sums, large sieve, …) | **`[OPEN, no API]`.** Fresh grep: no large sieve, no Chebotarev, no Bombieri–Vinogradov, no Dirichlet-polynomial mean value, no Pólya–Vinogradov, no Dirichlet GRH in `Mathlib/`. Even externally, the standard theorems have the wrong shape (§4) |

**Recommended Lean package (§3):** define the little-o form
`HTADHypFour/Two` as primary; prove the `∀ε` ε-form lemma (both
directions, one `iff` is fine); derive `SignedEquidHypFour/Two` (the
`c = 1/2` instance, plus a general-`δ` version); extract the per-prime
absolute bound and prove `err = o(Main) ⇒ HT-AD` for back-compatibility
only; compose the two complete chains. Do **not** make a ratio/liminf
Prop the primary definition.

## 1. Notation and the HT-AD ⟹ Signed derivation

### 1.1 Objects (both tracks)

Base 4 (Phase 15, `ProofGen/Erdos479/Phase15HDBridge.lean`):
`mainTermFour k p = ω_p/φ(d_p)` (`:76-77`),
`errFour k p = φ(d_p)⁻¹ Σ_{χ≠1} ‖T_p(χ)‖` (`:80-83`), and over
`admLeFour k X` (admissible `p ≤ X`, `:44-45`):

```
mainFour k X  = Σ mainTermFour          (:86-87)
errSumFour k X = Σ errFour              (:90-91)
nuSumFour k X  = Σ (nuFour k p : ℝ)     (:94-95)
```

Base 2 (`Phase16HDBridgeTwo.lean:196-215`): `mainTermTwo`, `errTwo`,
`mainTwo`, `errSumTwo`, `nuSumTwo` over `admLeTwo k X`, identically
shaped. Write `Main`, `Nu`, `Err` for the summed quantities (track
suppressed).

Three unconditional nonnegativities `[PROVED-LEAN]`, used repeatedly:

- `mainFour_nonneg : 0 ≤ mainFour k X` (`Phase15HDBridge.lean:421-424`),
  `mainTwo_nonneg` (`Phase16HDBridgeTwo.lean:542-545`) — sums of
  `ω/φ ≥ 0` (`positivity`, junk `φ = 0` included);
- `errSumFour_nonneg` / `errSumTwo_nonneg` (`Phase15:417-419`,
  `Phase16:538-540`);
- `Nu X ≥ 0` (sum of casts of naturals; no named lemma needed below
  except for monotonicity, §1.4).

The signed target `[PROVED-LEAN definitions]`:

```
SignedEquidHypFour k := ∃ X₀, ∀ X ≥ X₀, (1/2) * mainFour k X ≤ nuSumFour k X
  (Phase22SignedEquid.lean:36-37)
SignedEquidHypTwo  k := ∃ X₀, ∀ X ≥ X₀, (1/2) * mainTwo  k X ≤ nuSumTwo  k X
  (Phase22SignedEquid.lean:101-102)
```

with the already-proved closure
`(Main → ∞) ∧ SignedEquidHyp ⟹ (Nu → ∞) ⟹ (solutionSet k).Infinite`
(`Phase22SignedEquid.lean:40-61` base 4, `:105-128` base 2;
`Phase21ErrorBridge.lean:119-156` for the `Nu → ∞` bypass).
Phase 22 S1's HT-AD is equation (5) of
`research/phase22/PHASE22_SIGNED_THEORY.md:684-696`: full signed sum
`= o(Main(X))`, for every `ε > 0` eventually
`|Σ_{p≤X}(1/φ_p)Σ_{χ≠1}χ̄(a_p)T_p(χ)| ≤ ε·Main(X)`.

### 1.2 The derivation, with quantifiers `[PROVED]`

**Theorem (paper).** Let `f g : ℕ → ℝ` with `g X ≥ 0` for all `X`. If
`IsLittleO atTop (fun X => f X − g X) g`, then:

1. *(ε-form)* for every `c > 0`, `∃ X₀, ∀ X ≥ X₀, |f X − g X| ≤ c·g X`;
2. *(signed, `δ = 1/2`)* `∃ X₀, ∀ X ≥ X₀, (1/2)·g X ≤ f X`;
3. *(signed, general)* for every `δ ∈ (0,1)`,
   `∃ X₀, ∀ X ≥ X₀, δ·g X ≤ f X`.

Instantiated at `f = nuSumFour k`, `g = mainFour k` (resp. base 2),
(2) is exactly `SignedEquidHypFour/Two k`.

*Proof.* By Mathlib's characterization
(`Mathlib/Analysis/Asymptotics/Defs.lean:185-187`,
`isLittleO_iff`, alias `IsLittleO.bound`/`IsLittleO.of_bound`):
`IsLittleO atTop F g` unfolds to
`∀ ⦃c⦄, 0 < c → ∀ᶠ X in atTop, ‖F X‖ ≤ c·‖g X‖`.
Fix `c > 0` and unpack the eventually statement at `atTop`
(`Filter.eventually_atTop.mp`, as in the existing
`eventually_errSumFour_le_half_of_isLittleO`,
`Phase15HDBridge.lean:428-436`). For `X ≥ X₀`:

```
‖f X − g X‖ ≤ c·‖g X‖
⟹  |f X − g X| ≤ c·g X        (Real.norm_eq_abs; |g X| = g X by g X ≥ 0)
```

which is (1). For (2) take `c = 1/2` (positive by `norm_num`, the exact
idiom already used at `Phase15:432`): the left inequality of
`|f−g| ≤ g/2` gives `f − g ≥ −g/2`, i.e. `f ≥ g/2`. For (3) take
`c = 1 − δ ∈ (0,1)`: `f ≥ g − (1−δ)g = δ·g`. ∎

Remarks that matter for formalization:

- **`Main → ∞` is not used.** Only `∀ X, 0 ≤ Main X`, which is
  unconditional `[PROVED-LEAN]` (§1.1), stronger than "eventually".
  `Main → ∞` enters only afterwards, via the existing
  `tendsto_nuSum*_of_tendsto_main*_of_signed`.
- **The conversion needs `Main ≥ 0`, full stop.** Without it,
  `‖Main‖ = |Main|` and `|f−Main| ≤ c|Main|` does not give
  `f ≥ (1−c)Main` with the stated sign. In this project the hypothesis
  is discharged by `mainFour_nonneg`/`mainTwo_nonneg` for every `X`,
  so no eventually-nonnegativity side lemma is needed.
- **HT-AD also gives the upper side** `f ≤ (1+c)·g` eventually for
  every `c > 0`. Signed is one-sided and strictly weaker (§1.3).
- Edge case (no action needed): `IsLittleO` w.r.t. a bounded or
  zero-at-large-`X` denominator is a strong/weird statement, but the
  implication above is unconditional, and in the application
  `Main → ∞` is carried as a separate hypothesis.

### 1.3 Sharpness: what HT-AD gives beyond Signed; liminf/limsup forms

Cleanest hierarchy (all statements about fixed `k`, suppress it;
`δ`-forms are *inequality* forms, see the warning below):

```
HT-AD:  ∀ε>0 eventually |Nu − Main| ≤ ε·Main
  ⟹  (b½) eventually |Nu − Main| ≤ (1/2)·Main
  ⟹  (H-ev, δ=1/2) eventually Nu ≥ (1/2)·Main        [= SignedEquidHyp]
  ⟹  (H-ev_δ)  ∃δ>0 eventually Nu ≥ δ·Main           [= "liminf ratio > 0"]
  ⟹  (H-limsup_δ) ∃δ>0 ∀B ∃X≥B: Nu X ≥ δ·Main X      [= "limsup ratio > 0"]
  ⟹  Nu → ∞        [given Main → ∞ and Nu monotone]
```

No arrow reverses in general. Abstract countermodels (sequences
`f g : ℕ → ℝ`, `g X = X+1 ≥ 0`; these separate the *forms*, no
realizability in Erdős data is claimed):

- `f = 3g`: (H-ev, δ=1/2) holds, `|f−g| = 2g` is not `o(g)`. So
  Signed ⇏ HT-AD, and Signed ⇏ (b½).
- `f = (3/2)g`: (b½) holds with equality, HT-AD fails. So
  (b½) ⇏ HT-AD. Note (b½) is *two-sided* (`Nu ≤ (3/2)Main` too),
  hence strictly stronger than Signed_{1/2}.
- `f = (3/2)g` on even `X`, `f = 0` on odd `X`: (H-limsup, δ=1/2)
  holds, (H-ev) fails for every `δ > 0`. So limsup-form ⇏ liminf-form.

**Ratio forms, stated cleanly.** Assume `Main → ∞`, so `Main X > 0`
eventually and `Nu X / Main X` is eventually a genuine (non-junk)
ratio. Then, paper-level:

- `liminf_{X→∞} Nu/Main > 0` (in `[0,∞]`) ⟺ (H-ev_δ) for some `δ > 0`:
  if the liminf is `L ∈ (0,∞]`, any `0 < δ < L` works eventually
  (take `δ = L/2`, resp. `δ = 1` if `L = ∞`); conversely (H-ev_δ)
  gives liminf `≥ δ`.
- `limsup_{X→∞} Nu/Main > 0` ⟺ (H-limsup_δ) for some `δ > 0`.
- HT-AD + `Main → ∞` gives `Nu/Main → 1` (divide (1) by `Main > 0`):
  liminf = limsup = 1. HT-AD is thus *equidistribution-strength*,
  vastly stronger than either ratio-positivity form.

**Sufficiency for the chain.** Any fixed `δ > 0` in (H-ev) gives
`Nu → ∞` from `Main → ∞` (given `M`, take `X` with `Main X ≥ M/δ`;
`Nu X ≥ δ·Main X ≥ M`). The limsup form gives the same conclusion
**only with monotonicity of `Nu`** (arbitrarily large `X` with
`Nu X ≥ M`, promoted to all large `X`); without monotonicity a
spiking-then-dropping `Nu` is a countermodel. `Nu` here *is*
monotone (sums of nonnegative casts over the monotone family
`admLeFour_mono`, `Phase15:112-116`), but there is no named
`Monotone (nuSumFour k)` lemma in Lean (grep: only design docs) —
see §3, item L8.

**Warning — do not define the ratio/liminf forms directly in Lean.**
(a) `Nu X / Main X` at `Main X = 0` is junk (`0` in Lean), harmless
under `∀ᶠ` but poisonous in ∀-statements; (b) `Filter.liminf` /
`Filter.limsup` on `ℝ` carry junk-value conventions when the filter
image is empty/unbounded that make `0 < liminf …` painful to use;
(c) the inequality forms (H-ev_δ)/(H-limsup_δ) avoid division
entirely, at `Main X = 0` they correctly reduce to `0 ≤ Nu X`.
If the lead records the weakest forms at all, record them as in §3 L8,
as corollaries — never as the HT-AD definition.

### 1.4 Formal status of §1

The implications HT-AD ⟹ ε-form ⟹ Signed are
`[SCRATCH]`-verified twice: once generically (`f g : ℕ → ℝ`,
Appendix A.1, exit 0) and once project-shaped against the real
`mainFour_nonneg`/`SignedEquidHypFour` etc. (Appendix A.2, exit 0).
The scratch proofs are *literally* the `eventually_errSum*_le_half`
proof pattern (`Phase15:428-436`, `Phase16:549-557`) with
`abs_le.mp … |>.1` + `linarith`. The lead's versions should compile
by the same token; this audit does not claim them as repo theorems.

## 2. `err = o(Main)` ⟹ HT-AD, and strictness

### 2.1 Per-prime absolute bound: proved internally, not exported `[AUDIT]`

The named theorems state only one side:

```
mainTermFour_sub_errFour_le : mainTermFour k p − errFour k p ≤ (nuFour k p : ℝ)
  (Phase15HDBridge.lean:194-195; base 2: Phase16HDBridgeTwo.lean:310)
```

but their proofs establish the two-sided bound and discard half of it:
`hnormdiff : ‖(((nuFour k p : ℝ) − mainTermFour k p : ℝ) : ℂ)‖ ≤ errFour k p`
(`Phase15:306-321`, base 2 `Phase16:422-437`), converted by
`Complex.norm_real` to `|ν_p − main_p| ≤ err_p` (`Phase15:322-324`),
of which only `(abs_le.mp …).1` is used (`linarith` to the one-sided
conclusion). So the task premise "`|ν_p − main_p| ≤ err_p` (Phase 21)"
is `[PROVED]` in the proof bodies, `[AUDIT]`-confirmed, but the lead
must extract it as a lemma (§3 L3) — refactor the two proofs to prove
the absolute version first and derive the existing one-sided theorem
from `(abs_le.mp h).1`. No new mathematics, no new proof search.

### 2.2 Summation and squeeze `[PROVED]` — no hidden issue

Fix `X`. The three sums run over the *same* finset
`admLeFour k X` (`Phase15:86-95`), so pointwise in `X`:

```
Nu X − Main X = Σ_{p ∈ admLeFour k X} (ν_p − main_p)     [Finset.sum_sub_distrib]
|Nu X − Main X| ≤ Σ |ν_p − main_p|                        [Finset.abs_sum_le_sum_abs]
                ≤ Σ err_p = Err X                          [per-prime abs bound §2.1]
```

Then asymptotics is a pure squeeze. Two equivalent formal routes
(the first is recommended, §3 L5):

1. `‖Nu−Main‖ ≤ ‖Err‖` for all `X` (norms on `ℝ` are abs; `Err ≥ 0`
   `[PROVED-LEAN]`), i.e. `(fun X => Nu X − Main X) =O[atTop] Err`
   via `Asymptotics.isBigO_of_le`, composed with
   `Err =o[atTop] Main` by `Asymptotics.IsBigO.trans_isLittleO`
   (`Mathlib/Analysis/Asymptotics/Basic.lean:345-348`).
2. ε-form: `herr.bound hc` gives eventually `‖Err‖ ≤ c‖Main‖`; the
   pointwise bound upgrades the same eventually statement to
   `Nu−Main`.

The squeeze-from-per-prime-absolute step and the
`IsBigO.trans_isLittleO` step are both `[SCRATCH]`-compiled
project-shaped (Appendices A.2–A.3, exit 0).

Hidden-issue check, as tasked:

- *"`νSum−Main` as a function of `X` is the sum of per-prime
  differences"* — yes, at each fixed `X`, with the *same* index set
  for all three sums. The triangle inequality is applied to a finite
  sum per `X`, **before** any limit; there is no interchange of
  limits, no infinite sum, and no uniformity-in-`p` requirement
  beyond the unconditional per-prime bound (which holds for every
  admissible `p` by finite orthogonality).
- Admissibility side conditions are discharged by
  `mem_admLeFour_iff` (`Phase15:108-110`) for `p ∈ admLeFour k X`,
  exactly as in `mainFour_sub_errSumFour_le_nuSumFour` (`:331-337`).
- `errFour`'s junk cases (`φ(d_p) = 0` off admissibility) are
  irrelevant: summation is over admissible `p` only, and
  `errFour_nonneg` is unconditional (`positivity`).

### 2.3 Strict weakness: cancellation is the whole point `[PROVED]` + `[HEURISTIC]` warning

`err_p = φ_p⁻¹ Σ_{χ≠1} |T_p(χ)|` (absolute values inside, per prime,
`Phase15:80-83`), whereas the signed deviation is
`ν_p − main_p = φ_p⁻¹ Σ_{χ≠1} χ̄(a_p)T_p(χ)` (exact identity inside
the proof of `mainTermFour_sub_errFour_le`, `Phase15:264-305`;
Phase 22 §1.1 eq. (1)). HT-AD sums the signed deviations over `p`
*before* any absolute value; `err = o(Main)` bounds the sum of
absolute values. The implication in §2.2 loses cancellation twice
(across characters within `p`, across primes within `X`).

*Abstract strictness countermodel.* To the general squeeze
"pointwise `|dev_p| ≤ err_p` and `Σerr = o(Main)` ⟹ `Σdev = o(Main)`"
the converse fails: take blocks of two primes with
`(main, ν, dev) = (1,2,+1)` and `(1,0,−1)` alternating. After `2n`
primes: `Main = 2n`, signed sum `= 0` (HT-AD holds, difference `≤ 1`
at odd counts too), but `errSum ≥ Σ|dev| = 2n = Main`, so
`errSum/Main ≥ 1`, not `o(1)`. This separates the hypotheses as
formal statements (using only `|dev_p| ≤ err_p`); realizability by
actual `4^p − k` data is neither claimed nor needed.

*Load-bearing warning.* In the actual problem, `errSum = o(Main)` is
not merely stronger — it is heuristically **false**:
`err_p ≥ √(main_p − main_p²)` whenever `ω_p ≤ φ(d_p)`
(`[PROVED-LEAN]` `sqrt_mainTermFour_sub_sq_le_errFour`,
`Phase21ErrorBridge.lean:167-170`), while typically
`main_p = ω_p/φ(d_p) ≪ 1`, forcing `errSum/Main → ∞`-type behaviour
(Phase 21 §3.5: computed truncated L² ratios `8.31, 7.76, 5.84` and
growing; Phase 22 §6.2). HT-AD, by contrast, is heuristically true at
Poisson scale `Σdev ≍ √Main ≪ Main` (Phase 22 §6.5). **Consequence
for the lead:** prove `err = o(Main) ⇒ HT-AD` (L5) only as a logical
back-compatibility lemma (it makes the Phase-21 conditional chains
`Phase21ErrorBridge.lean:89-113` superfluous-but-valid corollaries of
the signed chain). Do not route any attempt to *prove* HT-AD through
bounding `errSum`; that premise cannot be established. For the same
reason the intermediate premise `Σ_p |ν_p − main_p| = o(Main)`
(absolute deviations, still no cross-`p` cancellation) is also
heuristically false at Poisson scale (`Σ√main_p ≫ Main`); this audit
recommends not defining it.

## 3. Recommended Lean formalization package (exact statements)

Suggested placement: new module `ProofGen/Erdos479/Phase23HTAD.lean`
importing `ProofGen.Erdos479.Phase22SignedEquid` (which transitively
has Phase 15/16 definitions), mirroring the project's Four/Two
duplication pattern. Names below use the project's
`…HypFour/Two` convention. Everything in L1–L7 is elementary plumbing
(norm/abs/`IsLittleO.bound` rewriting); no analytic input.

*Concordance with the working tree `[AUDIT]`.* As S3 finished this
audit, the tree already contained an untracked
`ProofGen/Erdos479/Phase23HTAD.lean` (not edited or built by S3)
implementing most of this package under shorter names:
`HTADFour`/`HTADTwo` (`:304-309`) = `HTADHypFour`/`HTADHypTwo` below;
`signedEquidHypFour_of_HTAD`/`...Two...` (`:312-333`) = L2 at
`δ = 1/2`; `abs_nuFour_sub_mainTermFour_le_errFour` (+Two,
`:33-169, 171-300`, by duplicating the orthogonality proofs in-module
rather than refactoring Phase 15/16 — acceptable, at ~270 lines of
duplication) = L3; `abs_nuSumFour_sub_mainFour_le_errSumFour` (+Two,
`:336-379`) = L4 in `|·|` form; `HTADFour_of_isLittleO_err` (+Two,
`:382-399`) = L5; complete chains (`:403-437`) = L7. Relative to that
file, the only additions this audit still recommends are the general
`c`/`δ` forms (L1 both directions with arbitrary `c > 0`, L2-general,
L6) — the working file has only the `δ = 1/2` instances — and,
optionally, L8. If the lead keeps the shorter `HTADFour` names, this
audit's `HTADHypFour` should be read as that definition.

### Primary definitions (little-o form) — define these

```lean
/-- **HT-AD (base 4).** Averaged signed equidistribution:
`νSum − Main = o(Main)` as `X → ∞`. Open analytic hypothesis
(Phase 22 eq. (5)); nothing here proves it. -/
def HTADHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun X => nuSumFour k X - mainFour k X) (mainFour k)

/-- **HT-AD (base 2).** -/
def HTADHypTwo (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun X => nuSumTwo k X - mainTwo k X) (mainTwo k)
```

This matches, verbatim in shape, the existing `err = o(main)`
hypotheses (`Phase21ErrorBridge.lean:93,107`), so the two `IsLittleO`
hypotheses become directly comparable (L5), and the Phase-22 paper
statement (5) is definitionally the `∀ε` form (L1).

### L1. ε-form (both directions; an `iff` is fine)

```lean
theorem eventually_abs_nuSumFour_sub_mainFour_le_of_HTADHypFour {k : ℤ}
    (h : HTADHypFour k) {c : ℝ} (hc : 0 < c) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → |nuSumFour k X - mainFour k X| ≤ c * mainFour k X

theorem htadHypFour_of_forall_eventually_abs_le {k : ℤ}
    (h : ∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      |nuSumFour k X - mainFour k X| ≤ c * mainFour k X) :
    HTADHypFour k
-- + base-2 analogues (mainTwo_nonneg substituted)
```

Both directions used `mainFour_nonneg` to rewrite `‖Main‖`;
`[SCRATCH]`-compiled generically (App. A.1). The `∀ε` forward
direction at `c = 1/2` is the "(b½)" form of the task — a lemma, not
a def (see "not recommended" below).

### L2. Signed consequences

```lean
theorem signedEquidHypFour_of_HTADHypFour {k : ℤ} (h : HTADHypFour k) :
    SignedEquidHypFour k
theorem signedEquidHypTwo_of_HTADHypTwo {k : ℤ} (h : HTADHypTwo k) :
    SignedEquidHypTwo k

-- general-δ form (proof: c := 1 − δ in L1):
theorem eventually_nuSumFour_ge_of_HTADHypFour {k : ℤ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (h : HTADHypFour k) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → δ * mainFour k X ≤ nuSumFour k X
-- + base-2 analogue
```

Proof of the first pair: §1.2 (`h.bound (show (0:ℝ) < 1/2 by norm_num)`,
`Real.norm_eq_abs` ×2, `abs_of_nonneg mainFour_nonneg`,
`(abs_le.mp hnorm).1`, `linarith`) — `[SCRATCH]`-compiled
project-shaped (App. A.2).

### L3. Per-prime absolute bound (prerequisite extraction, both tracks)

```lean
theorem abs_nuFour_sub_mainTermFour_le_errFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    |(nuFour k p : ℝ) - mainTermFour k p| ≤ errFour k p
theorem abs_nuTwo_sub_mainTermTwo_le_errTwo {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleTwoPrimes k) :
    |(nuTwo k p : ℝ) - mainTermTwo k p| ≤ errTwo k p
```

Implementation: refactor `mainTermFour_sub_errFour_le`
(`Phase15:194-324`) to prove L3 (end the proof at
`rw [Complex.norm_real] at hnormdiff; exact abs_le.mp hnormdiff`) and
derive the existing one-sided theorem by `linarith` from
`(abs_le.mp h).1`; same surgery at `Phase16:310-440`. Statements of
existing theorems unchanged.

### L4. Pointwise squeeze (unconditional, given L3)

```lean
theorem norm_nuSumFour_sub_mainFour_le_errSumFour {k : ℤ} (X : ℕ) :
    ‖nuSumFour k X - mainFour k X‖ ≤ ‖errSumFour k X‖
-- + base-2 analogue
```

Proof `[SCRATCH]`-compiled with L3 as hypothesis (App. A.3):
`Finset.sum_sub_distrib`, `Finset.abs_sum_le_sum_abs`,
`Finset.sum_le_sum` with `mem_admLeFour_iff.mp hp |>.2`,
`abs_of_nonneg errSumFour_nonneg`, closing `rfl` for `errSumFour`.

### L5. `err = o(Main)` ⟹ HT-AD (back-compatibility only, §2.3 warning)

```lean
theorem HTADHypFour_of_isLittleO_errSumFour {k : ℤ}
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour k) (mainFour k)) :
    HTADHypFour k :=
  (Asymptotics.isBigO_of_le Filter.atTop
    fun X => norm_nuSumFour_sub_mainFour_le_errSumFour X).trans_isLittleO herr
-- + base-2 analogue
```

`[SCRATCH]`-compiled with the squeeze as hypothesis (App. A.2).

### L6. General-δ tendsto lemma (needed only if liminf-form defs are adopted)

```lean
theorem tendsto_nuSumFour_of_tendsto_mainFour_of_signed_delta {k : ℤ} {δ : ℝ}
    (hδ : 0 < δ)
    (hm : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop)
    (hs : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → δ * mainFour k X ≤ nuSumFour k X) :
    Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop
-- + base-2 analogue
```

Proof `[SCRATCH]`-compiled generically (App. A.1): threshold
`hm (b / δ)`, `div_le_iff₀ hδ`, `linarith`. The existing
`tendsto_nuSum*_of_tendsto_main*_of_signed` is the `δ = 1/2` case.

### L7. Complete chains (one-liners composing existing lemmas)

```lean
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADHypFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hHT : HTADHypFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_tendsto_nuSumFour hk_even hk
    (tendsto_nuSumFour_of_tendsto_mainFour_of_signed
      (tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour hk habc hS)
      (signedEquidHypFour_of_HTADHypFour hHT))

theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_HTADHypTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hHT : HTADHypTwo k) :
    (solutionSet k).Infinite
  -- := solutionSet_infinite_of_tendsto_nuSumTwo hk1
  --      (tendsto_nuSumTwo_of_tendsto_mainTwo_of_signed
  --         (tendsto_mainTwo_of_eventually_omegaTwo_pos_of_tendsto_sumInvTotient hω
  --            (tendsto_sumInvTotientTwo_of_tendsto_sumInvPrimeTwo hS))
  --         (signedEquidHypTwo_of_HTADHypTwo hHT))
```

(signature of the first mirrors
`Phase22SignedEquid.lean:53-61`; second mirrors `:119-128`.)

### L8. (Optional) weakest limsup package — only as inequality forms

```
-- only if the lead wants the weakest usable hypothesis on record:
theorem monotone_nuSumFour (k : ℤ) : Monotone (nuSumFour k)
  -- Finset.sum_le_sum_of_subset_of_nonneg (admLeFour_mono ·) (cast nonneg)
def SignedLimsupHypFour (k : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧ δ * mainFour k X ≤ nuSumFour k X
theorem tendsto_nuSumFour_of_tendsto_mainFour_of_signedLimsup {k : ℤ}
    (hm : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop)
    (hs : SignedLimsupHypFour k) :
    Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop
-- + base-2 analogues; and HTADHypFour → SignedLimsupHypFour via L2 (δ = 1/2).
```

### Not recommended

- **(b½) as a definition.** `HTADHalfBoundFour k := ∃ X₀ ∀ X ≥ X₀,
  |Nu−Main| ≤ (1/2)Main` is L1 at `c = 1/2`: useful as a lemma name,
  pointless as a def, and strictly stronger than the Signed target
  (it also asserts `Nu ≤ (3/2)Main`). The ε-form for *all* `c > 0`
  is the HT-AD content; proving only `c = 1/2` would leave the
  analytic target mis-stated.
- **Ratio/liminf/limsup definitions via `/` or `Filter.liminf`.**
  See §1.3 warning. If recorded, use L8's inequality forms.
- **Any per-prime HT-AD** (`∀ p, |ν_p − main_p| ≤ ε·main_p` etc.):
  false (§2.3/Phase 22 §1.2(5)) and not what the sums need.
- **Proving HT-AD via L5's premise.** §2.3: premise heuristically false.

*Effort estimate for the lead:* L1/L2/L5/L7 are copy-patterns of
existing proofs (~10 lines each ×2 tracks); L3 is a refactor of two
existing proofs with no statement changes; L4 is the App. A.3 calc
(~12 lines ×2); L6/L8 optional. Main risks are purely syntactic:
the doubled `Real.norm_eq_abs` rewrite, implicit-`c` inference in
`h.bound (show (0:ℝ) < 1/2 by norm_num)`, and `δ * main` vs
`(1/2) * main` commutations for `linarith`.

## 4. Does HT-AD follow from Mathlib? `[OPEN, no API]`

**Verdict: no.** Fresh grep of `.lake/packages/mathlib/Mathlib` by S3
(Phase 23), confirming and extending Phase 21 §2
(`research/phase21/PHASE21_EQUIDISTRIBUTION_AUDIT.md:110-143`):

| Sought API | Grep result `[AUDIT]` |
|---|---|
| Large sieve inequality (`largeSieve`, `LargeSieve`, `large sieve`) | **0 hits** in `Mathlib/` |
| Chebotarev (any form) | **0 hits** |
| Bombieri–Vinogradov | **0 hits** in `Mathlib/`; sole hit repo-wide is the wishlist entry `docs/1000.yaml:3241` ("Bombieri–Friedlander–Iwaniec theorem" — a different theorem, no declaration) |
| Mean value theorem for Dirichlet polynomials / `Dirichlet.*polynomial` | **0 hits** |
| Pólya–Vinogradov (`Polya`, `Vinogradov` character-sum bounds) | **0 hits** in `Mathlib/NumberTheory/` |
| GRH for Dirichlet `L` (`GeneralizedRiemann…`, Dirichlet RH Prop) | **absent, not even defined**; only RH for `ζ` exists |
| Explicit formula relating `ψ(x,χ)` to zeros | **0 hits** |

What is present but insufficient (Phase 21 §2 rows, re-confirmed where
noted): finite character orthogonality — already consumed to prove
the per-prime identity (§2.1); Gauss-sum norm `√N`
(`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:460-463`);
nonvanishing on `Re s ≥ 1`; PNT in arithmetic progressions at *fixed*
modulus with `o(x)` error and **no uniformity in the modulus**
(fatal here: `{p : d_p = d}` is finite for fixed `d`; Phase 22 §2 D4);
`NumberField.DirichletDensity` definitions + `0 ≤ δ ≤ 1` only, no
computed density; framework `SelbergSieve`
(`Mathlib/NumberTheory/SelbergSieve.lean:77`) — upper-bound sieve
with assumed remainder estimates, no character cancellation and no
lower-bound equidistribution.

Even as external mathematics, the standard candidates do not have
HT-AD's shape (Phase 22 §§3–5, summarized for the record): the large
sieve bounds *upper* second moments
`Σ_{e≤Q}Σ_χ* |Σ_{p≤X} a_p χ(p)|² ≪ (X+Q²)Σ|a_p|²` and needs
`Q² ≪ X`, whereas HT-AD needs a *signed first moment with main term*
over `p ∈ P_k` (no known AP density), with characters mod
`d_p = ord_p(4)` depending on the summation variable `p`, weighted by
`χ̄(a_p)`, over divisor sets of `4^p − k` whose dual moduli `e_q`
range up to `4^X` (Phase 22 D1–D5). Bombieri–Vinogradov/GRH
equidistribute *all primes* in APs — the wrong set, with errors
exponentially larger than `ω_p` in the `q`-aspect (Phase 22 §4).
Chebotarev in `ℚ(ζ_{d_p}, k^{1/d_p})` counts the wrong set even if
uniform-effective (Phase 22 §3). HT-AD remains a new theorem-to-prove
about exponential-sequence values with index-dependent modulus
(Phase 22 §7). The §3 package is conditional plumbing only, and
L5's premise must not be mistaken for a Mathlib-available input.

## 5. Red-team checklist for the lead's formalization

1. HT-AD def must be `(fun X => nuSumFour k X − mainFour k X)` vs
   `mainFour k` — sums, not per-prime terms, not `errSumFour`, no
   division, no ratio.
2. L2 needs only `mainFour_nonneg` (∀X); do not add a
   `Tendsto mainFour …` or eventual-positivity hypothesis to L1/L2.
3. `IsLittleO.bound` takes implicit `c`; copy the existing idiom
   `h.bound (show (0 : ℝ) < 1 / 2 by norm_num)` (Phase 15:432,
   Phase 16:553) rather than fighting unification.
4. L3 extraction must leave `mainTerm*_sub_err*_le` statements
   untouched (16+ downstream uses); derive them from L3.
5. L5 is valid but its premise is heuristically false (§2.3) —
   label docstrings accordingly ("logical comparison; premise not
   expected to hold"), lest a future reader attacks HT-AD via `err`.
6. After formalizing: `lake build` exit 0, zero `sorry` warnings,
   `#print axioms` on every new theorem (only `propext`,
   `Classical.choice`, `Quot.sound` expected) per `AGENTS.md` §3–4.
   This audit claims no repo Lean theorem.

## Appendix A. Scratch Lean verification (S3, temp files, exit 0)

Commands run (Windows, repo root):
`lake env lean C:\Users\davea\AppData\Local\Temp\opencode\htad_scratch.lean`
→ `EXIT:0`, no diagnostics;
`lake env lean C:\Users\davea\AppData\Local\Temp\opencode\htad_project_scratch.lean`
→ `EXIT:0`;
`lake env lean C:\Users\davea\AppData\Local\Temp\opencode\htad_squeeze_scratch.lean`
→ `EXIT:0`.
No `lake build`; scratch files live outside the repo and are not
deliverables. Decisive snippets:

### A.1 Generic patterns (`ℕ → ℝ`, `g ≥ 0` pointwise)

```lean
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Tactic.Linarith
open Filter Asymptotics

theorem signed_of_htad {f g : ℕ → ℝ} (hg : ∀ X, 0 ≤ g X)
    (h : IsLittleO atTop (fun X => f X - g X) g) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (1 / 2) * g X ≤ f X := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (h.bound (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨X₀, fun X hX => ?_⟩
  have hnorm := hX₀ X hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg X)] at hnorm
  have hle := (abs_le.mp hnorm).1
  linarith

theorem htad_of_epsilon {f g : ℕ → ℝ} (hg : ∀ X, 0 ≤ g X)
    (h : ∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → |f X - g X| ≤ c * g X) :
    IsLittleO atTop (fun X => f X - g X) g := by
  refine IsLittleO.of_bound fun c hc => ?_
  obtain ⟨X₀, hX₀⟩ := h c hc
  filter_upwards [eventually_ge_atTop X₀] with X hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg X)]
  exact hX₀ X hX

theorem htad_of_err {d e g : ℕ → ℝ} (hde : ∀ X, ‖d X‖ ≤ ‖e X‖)
    (he : IsLittleO atTop e g) : IsLittleO atTop d g :=
  (isBigO_of_le atTop hde).trans_isLittleO he

theorem tendsto_of_signed_delta {f g : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : Tendsto g atTop atTop)
    (hs : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → δ * g X ≤ f X) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop] at hg ⊢
  intro b
  obtain ⟨X₀, hX₀⟩ := hs
  filter_upwards [hg (b / δ), eventually_ge_atTop X₀] with X hXg hXX₀
  have h1 := hX₀ X hXX₀
  have h2 : b ≤ δ * g X := by
    have h3 : b / δ ≤ g X := hXg
    rw [div_le_iff₀ hδ] at h3
    linarith [h3]
  linarith
```

(`epsilon_of_htad` and `abs_sum_diff_le` were also in this file and
compiled; omitted here for brevity — L1-forward is the same
`h.bound hc` pattern as `signed_of_htad`, and `abs_sum_diff_le` is
the finite-sum triangle step of A.3 stated abstractly.)

### A.2 Project-shaped (real definitions, squeeze as hypothesis)

```lean
import ProofGen.Erdos479.Phase22SignedEquid
open Filter Asymptotics ProofGen.Erdos479

def HTADHypFourS (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (fun X => nuSumFour k X - mainFour k X) (mainFour k)

theorem signedEquidHypFour_of_HTADHypFourS {k : ℤ} (h : HTADHypFourS k) :
    SignedEquidHypFour k := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (h.bound (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨X₀, fun X hX => ?_⟩
  have hnorm := hX₀ X hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg mainFour_nonneg] at hnorm
  have hle := (abs_le.mp hnorm).1
  linarith
-- signedEquidHypTwo_of_HTADHypTwoS: identical with Two names.

theorem HTADHypFourS_of_isLittleO_errSumFour {k : ℤ}
    (hsqueeze : ∀ X : ℕ,
      ‖nuSumFour k X - mainFour k X‖ ≤ ‖errSumFour k X‖)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour k) (mainFour k)) :
    HTADHypFourS k :=
  (Asymptotics.isBigO_of_le Filter.atTop hsqueeze).trans_isLittleO herr
```

### A.3 Squeeze from per-prime absolute bound (L4, with L3 as hypothesis)

```lean
import ProofGen.Erdos479.Phase22SignedEquid
open Filter Asymptotics ProofGen.Erdos479

theorem norm_nuSumFour_sub_mainFour_le_errSumFour_of_perPrimeAbs {k : ℤ} (X : ℕ)
    (habs : ∀ p ∈ admissibleFourPrimes k,
      |(nuFour k p : ℝ) - mainTermFour k p| ≤ errFour k p) :
    ‖nuSumFour k X - mainFour k X‖ ≤ ‖errSumFour k X‖ := by
  have hdiff : nuSumFour k X - mainFour k X =
      ∑ p ∈ admLeFour k X, ((nuFour k p : ℝ) - mainTermFour k p) := by
    unfold nuSumFour mainFour
    rw [Finset.sum_sub_distrib]
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg errSumFour_nonneg]
  calc |∑ p ∈ admLeFour k X, ((nuFour k p : ℝ) - mainTermFour k p)|
      ≤ ∑ p ∈ admLeFour k X, |(nuFour k p : ℝ) - mainTermFour k p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ admLeFour k X, errFour k p :=
        Finset.sum_le_sum fun p hp =>
          habs p (mem_admLeFour_iff.mp hp).2
    _ = errSumFour k X := rfl
```

## Appendix B. Sources

- Definitions/nonnegativity/little-o idiom:
  `ProofGen/Erdos479/Phase15HDBridge.lean:76-95, 108-116, 194-195,
  306-324, 331-337, 411-436`;
  `ProofGen/Erdos479/Phase16HDBridgeTwo.lean:196-215, 310, 422-440,
  528-557`.
- Signed hypothesis and chains:
  `ProofGen/Erdos479/Phase22SignedEquid.lean:36-61, 101-128`;
  `ProofGen/Erdos479/Phase21ErrorBridge.lean:89-156, 167-170`.
- Paper HT-AD statement and obstruction analyses:
  `research/phase22/PHASE22_SIGNED_THEORY.md` §1 (`:94-160`), §3.4
  (`:413-430`), §4 (`:434-511`), §6 (`:577-678`), §7 (`:682-724`).
- Absolute-error falsity mechanism and Mathlib absence table:
  `research/phase21/PHASE21_EQUIDISTRIBUTION_AUDIT.md` §2
  (`:110-143`), §3.5 (`:288-334`), §4 (`:338-439`).
- Mathlib API points: `Mathlib/Analysis/Asymptotics/Defs.lean:185-193`
  (`isLittleO_iff`, `IsLittleO.bound`);
  `Mathlib/Analysis/Asymptotics/Basic.lean:337-412`
  (`IsBigO.trans_isLittleO`, `isBigO_of_le`);
  `Mathlib/NumberTheory/LSeries/Nonvanishing.lean:460-463`;
  `Mathlib/NumberTheory/SelbergSieve.lean:77`.

*End of audit.*
