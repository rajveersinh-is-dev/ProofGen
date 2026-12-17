# Phase 25 (S3) — MV (Double-Sum) Derivation: Red-Team Audit

**Scope.** Audit of the Phase-25 plan to (1) define the double-sum form
`AvgCharDoubleSumFour k X := Σ_{p∈admLe} Σ_{q∈bigPrimeDivsFour k p} (φ(d_p):ℂ)⁻¹ Σ_{χ≠1} χ(a_p⁻¹)χ(q)`,
(2) prove `AvgCharSumFour = AvgCharDoubleSumFour` per prime via
`Finset.mul_sum`/`Finset.sum_comm`, (3) define
`MVHypFour k := IsLittleO atTop (AvgCharDoubleSumFour k) (fun X => ((mainFour k X:ℝ):ℂ))`
and derive `AvgCharHypFour k` from it by congruence, and (4) check the
k=27 pair-formalization route. Strength variants (absolute values inside,
L² over p) are audited in §3.

**Deliverable.** This file only. No repo Lean file was edited and no
`lake build` was run. Scratch checks (allowed) were run with
`lake env lean <tempfile>` against the current tree (Appendix A); they
verify formalization patterns, they are not repo theorems. The lead must
still run `lake build` + `#print axioms` after formalizing
(`AGENTS.md` §3–4).

**Labels.** `[CONFIRMED]` = survives with evidence; `[REPACKAGING]` =
exact equality of functions/propositions, no strength change;
`[HEURISTIC-FALSE]` = false at natural (Poisson/Parseval) scale, not a
proof of falsity; `[SCOPE ERROR]` = true only in a narrower scope than
stated. `[SCRATCH]` = compiled by S3 in a temp file (Appendix A);
`[AUDIT]` = read/grep of repo or pinned Mathlib; `[PROVED-LEAN]` =
already kernel-checked in repo.

## 0. Executive verdict

| # | Item | Verdict |
|---|---|---|
| 1 | Rearrangement `φ⁻¹Σ_χχ(a⁻¹)Σ_qχ(q) = Σ_q φ⁻¹Σ_χχ(a⁻¹)χ(q)`, summed `AvgCharSumFour = AvgCharDoubleSumFour` | **[CONFIRMED]** `[SCRATCH]` generic + project-shaped, exit 0. Pure finite-sum algebra; **no admissibility/`NeZero` needed** for the rearrangement itself. `Finset.sum_comm` applies only after `Finset.mul_sum` distribution (calc order matters, §1) |
| 2 | `MVHypFour ⟹ AvgCharHypFour` by `IsLittleO` congruence | **[CONFIRMED]** `[SCRATCH]`. Exact names: `Asymptotics.IsLittleO.congr'` (`Basic.lean:203`) with `Filter.EventuallyEq.of_eq` + `Filter.EventuallyEq.rfl`; even simpler `IsLittleO.congr_left` (pointwise, `:210`) — recommended (§2) |
| 3a | Proposed `MVHypFour` (signed double sum) vs `AvgCharHypFour` | **[REPACKAGING]** — identical after rearrangement; in fact `MVHypFour ⟺ AvgCharHypFour ⟺ HTADFour`, same analytic content. No weaker, no stronger, no easier (§3.1) |
| 3b | MV-abs `Σ_p\|D_p\| = o(Main)` (`\|·\|` inside over p) | **Stronger** than AvgChar (triangle) and **[HEURISTIC-FALSE]**: Poisson ratio `ΣE\|D_p\|/Main ≍ 0.7–2` for the dominant `main_p ≤ 1` mass (computed DevRatio ≈1.07–1.61, Phase 21). Not literally err-strength: it sits strictly between `err=o` and AvgChar logically (§3.2) |
| 3c | MV-abs-χ (abs inside over χ too) | `= errSumFour` definitionally; **[HEURISTIC-FALSE]** via proved `err_p ≥ √(main_p−main_p²)₊` (Phase 21) with `Σ√main/Main` computed 11–14 and growing (§3.3) |
| 3d | MV-L2 `Σ_p\|D_p\|² = o(Main²/N(X))`, `N=\|admLeFour\|` | Implication to AvgChar by Cauchy–Schwarz **[CONFIRMED]** (prompt computation correct); hypothesis **[HEURISTIC-FALSE]**, verified: Poisson `E\|D_p\|² = main_p`, so `Σ\|D_p\|² ~ Main ≫ Main²/N` by factor `N/Main → ∞`. **Recommend lead NOT formalize MV-L2 as a sufficient route** (§3.4) |
| 4 | k=27 pair route | **[CONFIRMED, with name correction]** — the theorem is `trackF_pair_mem_A` (`TrackFAnalyticDynamics.lean:183`), *not* in `Phase15OddSupply` (which contains neither `trackF_pair_mem_A` nor any `mem_A_of_pair`; the latter name does not exist in `ProofGen/`). Odd-k inapplicable analogue `reciprocalTwo_mem_A` needs `Even k`. The sole Phase-25 seed is **already formalized** (`gap_twenty_seven_second_witness`); plain `decide` re-proof compiled `[SCRATCH]` (§4) |

**Top risk (§6).** Interpretive: `MVHypFour` is AvgCharHyp/HT-AD under
finite-sum commutativity. Calling it a “mean-value hypothesis” does not
make any mean-value theorem (large sieve/BV — absent from Mathlib,
wrong support/shape here, Phase 24 §2.4/§3) applicable. The nearest
formal trap is formalizing a *sufficient-but-false* variant (MV-L2 or
MV-abs) and reporting its easy implication to AvgCharHyp as progress.

Notation (base 4; Phase 24 forms): `d_p = ordFour p`,
`a_p = ((discLogFour k p:ℕ):ZMod d_p)`, `φ_p = Nat.totient d_p`,
`ℬ_p = bigPrimeDivsFour k p`, `T_p(χ) = charSumFour k p χ = Σ_{q∈ℬ_p}χ(q)`
(`Phase15HDBridge.lean:71-73`), `m_p = mainTermFour k p = ω_p/φ_p` (`:76-77`),
per-prime complex deviation
`D_p := ((ν_p − m_p:ℝ):ℂ) = φ_p⁻¹Σ_{χ≠1}χ(a_p⁻¹)T_p(χ)`
(`nuFour_sub_mainTermFour_eq`, `Phase24AvgChar.lean:35-39`),
`Main(X) = mainFour k X`, `N(X) = (admLeFour k X).card`,
`S(X) = Σ_{p adm≤X} D_p = AvgCharSumFour k X` (`:282-286`, `:304-314`).

## 1. Rearrangement correctness — [CONFIRMED] `[SCRATCH]`

### 1.1 Generic finite-sum identity

For `s : Finset ι`, `t : Finset κ`, `cφ d : ℂ`-valued data: the prompt
form `(Σ_χ c_χ * Σ_q f_{χ,q}) = Σ_q Σ_χ c_χ f_{χ,q}` and the
`φ⁻¹`-factored form both compiled (generic scratch, App. A):

```lean
theorem rearrange_phi_outside (s : Finset ι) (t : Finset κ)
    (cφ : ℂ) (d : ι → ℂ) (f : ι → κ → ℂ) :
    cφ * (∑ i ∈ s, d i * ∑ j ∈ t, f i j)
      = ∑ j ∈ t, cφ * ∑ i ∈ s, d i * f i j := by
  calc cφ * (∑ i ∈ s, d i * ∑ j ∈ t, f i j)
      = ∑ i ∈ s, cφ * (d i * ∑ j ∈ t, f i j) := Finset.mul_sum _ _ _
    _ = ∑ i ∈ s, ∑ j ∈ t, cφ * (d i * f i j) := by
        apply Finset.sum_congr rfl; intro i _
        rw [← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [mul_assoc]
    _ = ∑ j ∈ t, ∑ i ∈ s, cφ * (d i * f i j) := Finset.sum_comm
    _ = ∑ j ∈ t, cφ * ∑ i ∈ s, d i * f i j := by
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
```

Exact signatures (`#check` in scratch, exit 0):

```
Finset.sum_comm : ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y
Finset.mul_sum  : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i
```

**Applicability traps found (both hit in S3's first drafts, both cheap):**

- `Finset.sum_comm` does **not** rewrite the χ-major side directly:
  the summand is `c_χ * Σ_q f`, not `Σ_q (·)`. In a `calc` the
  `Finset.sum_comm` step is a *term* after two `mul_sum` distributions
  (as above, and as in the repo's own `hsum_id` step,
  `Phase24AvgChar.lean:90`). A bare `rw [Finset.sum_comm]` on the
  equation goal instead rewrites the q-major (RHS) side first — also
  closable (generic `rearrange_plain` compiled that way), but fragile
  to read. Prefer the explicit calc.
- Distribution order: `cφ * (d * Σ)` needs `← mul_assoc` **before**
  the distributing `Finset.mul_sum` in the generic calc; reversing
  them fails with “pattern `?a * (?b * ?c)` not found” (S3 draft 1).
  In the project-shaped per-prime step the robust closer is
  `simp only [charSumFour, Finset.mul_sum]`, which distributes both
  factors regardless of order (S3 draft 2 failure, App. A).

### 1.2 `φ⁻¹` placement — all constant-per-p placements equal

`φ_p⁻¹` depends only on `p`, not on `q` or `χ`, so every placement is
the same function (all three compiled `[SCRATCH]`):

| Placement | Summand per `(p,q)` |
|---|---|
| (proposed) outside χ-sum | `(φ_p:ℂ)⁻¹ * Σ_{χ≠1} χ(a_p⁻¹) * χ(q)` |
| inside per term | `Σ_{χ≠1} (φ_p:ℂ)⁻¹ * (χ(a_p⁻¹) * χ(q))` |
| folded into `c_χ` | `Σ_{χ≠1} ((φ_p:ℂ)⁻¹ * χ(a_p⁻¹)) * χ(q)` |

Only restriction: the factor must stay **inside** `Σ_p` (it varies
with `p`); it cannot be pulled outside the p-sum. Erase must match on
both sides (`Finset.univ.erase 1`, `open Classical` for the
`DecidableEq (DirichletCharacter ℂ d_p)` instance, as in
`Phase24AvgChar.lean:33`): summing over all `χ` would give `ν_p`, not
`ν_p − m_p` (principal term `ω_p/φ_p`), the Phase-24 trap.

### 1.3 Project-shaped identity (no admissibility needed)

Scratch defs (suffix `S`) and theorems compiled exit 0 (App. A), with
the proposed summand spelled exactly as
`χ (((discLogFour k p:ℕ):ZMod (ordFour p))⁻¹) * χ (q:ZMod (ordFour p))`:

```lean
noncomputable def AvgCharDoubleSumFourS (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, ∑ q ∈ bigPrimeDivsFour k p,
    (Nat.totient (ordFour p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p))

theorem perPrime_rearrange {k : ℤ} (p : ℕ) :   -- NO admissibility hypothesis
    (Nat.totient (ordFour p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ
      = ∑ q ∈ bigPrimeDivsFour k p, …(as in def)…
  -- calc: Finset.mul_sum; simp only [charSumFour, Finset.mul_sum];
  --       Finset.sum_comm; ← Finset.mul_sum   (§1.1/App. A)

theorem avgChar_eq_double (k : ℤ) (X : ℕ) :
    AvgCharSumFour k X = AvgCharDoubleSumFourS k X := by
  unfold AvgCharSumFour AvgCharDoubleSumFourS
  exact Finset.sum_congr rfl (fun p _ => perPrime_rearrange p)
```

Point worth stating: unlike the orthogonality identity
`nuFour_sub_mainTermFour_eq` (needs `p` admissible: unit `a_p`,
`NeZero d_p`, `discLogFour_spec`), the rearrangement is pure
`Finset.mul_sum`/`sum_comm` algebra in the commutative ring ℂ and
holds for **every** `p` (even junk `d_p`, `φ_p = 0` with `0⁻¹ = 0` in
ℂ). Do not add `hp : p ∈ admissibleFourPrimes k` to the rearrangement
lemma; it is unnecessary friction. (That `exact` closed against the
repo's `AvgCharSumFour` unfolding also confirms the scratch summand
spelling is syntactically the repo's, `χ(a_p⁻¹)` direction included.)

## 2. `IsLittleO` congruence — [CONFIRMED] `[SCRATCH]`

Exact lemma names in pinned Mathlib (`Mathlib/Analysis/Asymptotics/Basic.lean`),
all `#check`-verified and exercised in scratch (exit 0):

```lean
theorem Asymptotics.IsLittleO.congr'  (h : f₁ =o[l] g₁)
    (hf : f₁ =ᶠ[l] f₂) (hg : g₁ =ᶠ[l] g₂) : f₂ =o[l] g₂        -- :203
theorem Asymptotics.IsLittleO.congr   (h : f₁ =o[l] g₁)
    (hf : ∀ x, f₁ x = f₂ x) (hg : ∀ x, g₁ x = g₂ x) : f₂ =o[l] g₂  -- :206
theorem Asymptotics.IsLittleO.congr_left (h : f₁ =o[l] g)
    (hf : ∀ x, f₁ x = f₂ x) : f₂ =o[l] g                        -- :210
Filter.EventuallyEq.of_eq : f = g → f =ᶠ[l] g
Filter.EventuallyEq.rfl   : f =ᶠ[l] f
```

The prompt's “`EventuallyEq of_eq refl`” is correct modulo the
`Filter.` prefix (required unless `open Filter` is in scope; the
Phase-24 module opens only `Classical`, `Phase24AvgChar.lean:33`).
Compiled idioms (generic + project-shaped, App. A), in increasing
plumbing order:

```lean
-- (i) congr' with of_eq + rfl (needs funext first)
h.congr' (Filter.EventuallyEq.of_eq (avgChar_fun_eq_double k).symm)
  Filter.EventuallyEq.rfl
-- (ii) congr_left pointwise (RECOMMENDED: no funext step)
h.congr_left (fun X => (avgChar_eq_double k X).symm)
-- (iii) bare rw under the unfolded defs (for the iff form)
unfold MVHypFourS AvgCharHypFour; rw [avgChar_fun_eq_double k]
```

Direction discipline: `MVHypFour` talks about the double sum
(`f₁ = AvgCharDoubleSumFour k`), the target about `AvgCharSumFour`
(`f₂`). The needed pointwise fact is therefore
`∀ X, Double X = Avg X`, i.e. `(avgChar_eq_double k X).symm` — writing
it the other way round fails to typecheck against `congr_left`'s
expected `∀ x, f₁ x = f₂ x`, so the trap is compile-caught, not silent.
No side conditions arise: the right-hand functions are syntactically
identical (`fun X => ((mainFour k X:ℝ):ℂ)`), so `hg`/`rfl` is exact;
no `Main → ∞`, no eventual positivity, no division by `Main` (the
`Main X = 0` junk at small `X` is handled by the norm/bound form of
`IsLittleO` itself, Phase 24 §2). Note the two functions are **not**
definitionally equal (different sum order/folding), so plain `exact h`
will not unify — one of (i)–(iii) is required.

Recommendation: prove the **iff** (`MVHypFour_iff_AvgCharHypFour`, via
(iii) or two `congr_left`s), not only the forward derivation. The iff
statement itself documents the repackaging (§3.1) in the theorem name
and prevents later misquotation as a weakening.

## 3. Strength audit

### 3.1 Proposed signed double sum: [REPACKAGING]

`avgChar_eq_double` is a pointwise equality of the two ℂ-valued
functions (for all `k, X`, §1.3). Hence, by §2 (or `funext`+`rw`),

```
MVHypFour k  ⟺  AvgCharHypFour k  ⟺  HTADFour k        (Phase 24:330-342)
```

as propositions — same strength, same open analytic content: signed
first-moment cancellation `Σ_p φ_p⁻¹Σ_{χ≠1}χ(a_p⁻¹)T_p(χ) = o(Main)`
with `p`-dependent coefficients/support `ℬ_p = {q>p prime : q∣4^p−k}`
and varying moduli `d_p ≤ X/2`. Regrouping the finite sum by `q`
(proposed form) or by modulus `e = d_p` (Phase 24 audit §2.4,
“MV-exp”) are both exact partitions of the same sum; neither imports
any large-sieve/BV/mean-value theorem (Phase 24 audit §3: 0 Mathlib
hits; standard forms have wrong support, wrong length `N≍4^X`, wrong
moment). **Verdict: [REPACKAGING].** The double-sum form is a
legitimate *normal form* (it exposes the χ(q) kernel for future
analytic attacks); it is not a reduction in strength and must not be
reported as analytic progress toward HT-AD.

### 3.2 MV-abs-p: `A(X) := Σ_{p adm≤X} |D_p| = o(Main)` — stronger, [HEURISTIC-FALSE]

Here `|D_p| = |ν_p − m_p|` (real, since `D_p` is a real cast), and the
absolute value is taken after both inner sums. Logical position
(both implications formalizable in a few lines; the second compiled
`[SCRATCH]` as `littleO_of_abs_bound`, App. A, via `norm_sum_le` +
`isLittleO_iff`):

```
err = o(Main)  ⟹  A = o(Main)  ⟹  S = o(Main)  (AvgCharHyp)
                  (err_p ≥ |D_p| by triangle over χ, Phase24 hS_le)
```

Both arrows are strict as statements about sequences satisfying the
definitional constraints: alternating `dev = ±1, main = 1` gives
`A = Main` but `|S| ≤ 1` (separates A from AvgChar; Phase 23/24
countermodel), and e.g. class counts `N=(1,2,0)` over `φ=3` classes
with named class the first give `dev = 0` but `err_p = 2√3/3 > 0`
(separates err from A). So MV-abs-p is **strictly between** `err=o`
and AvgChar — the prompt's “err=o-strength” is right that it is
stronger-than-AvgChar and false-ish, wrong if read as *equal* to
err-strength.

Heuristic truth value: **false**, at ratio `≍ 1`, not `→ ∞`. Under
`ν_p ~ Poisson(m_p)` (resp. `Binomial(ω_p,1/φ_p)`), S3 numeric check
(App. A):

| λ=m_p | E\|N−λ\| | E\|N−λ\|/λ | E(N−λ)²/λ |
|---|---|---|---|
| 0.001 | 0.001998 | 1.998 | 1 |
| 0.1 | 0.181 | 1.81 | 1 |
| 1 | 0.736 | 0.736 | 1 |
| 10 | 2.50 | 0.25 | 1 |

For `λ ≤ 1`, `E|D_p| ∈ [0.73, 2]·m_p`; the dominant main mass has
`m_p ≪ 1` (median `φ(d_p) > 10⁴` at `X=10⁵`, `main_p^{lb} ≤ 1`
everywhere computed, Phase 21 §3.3/§3.5), so `Σ E|D_p| ≍ Main` with
ratio bounded away from 0 — `A = o(Main)` fails heuristically.
Corroborated by computed truncated DevRatio
`Σ|ν_Q−main_Q|/Σmain_Q = 1.61, 1.07, 0.42` at `X=10⁵`
(`k=18,36,10`; Phase 21 §3.3 table), stable across checkpoints
(truncation caveat as there).

**Correction to prior-audit phrasing (verdict unchanged).** Phase 23
(`PHASE23_HTAD_AUDIT.md:316-319`) and Phase 24 S2
(`PHASE24_AVGCHAR_AUDIT.md:216-218`) motivate falsity of
`Σ|dev| = o(Main)` by “`Σ√main_p ≫ Main`”. That proxy is the **RMS**
scale `√m_p = √(E|D_p|²)`, not the mean-absolute scale: for
`m_p ≪ 1`, `E|D_p| ≈ 2m_p ≪ √m_p` (rare-hit domination of the second
moment; deterministically `ν_p=0` gives `|D_p| = m_p ≪ √m_p`, so the
proved bound `err_p ≥ √(m_p−m_p²)` — an `L¹`-over-χ bound — does
**not** lower-bound `|D_p|`). The correct Poisson ratio for MV-abs-p
is `≍1` (table above, DevRatio), while `Σ√main_p/Main ≈ 11–14`
growing is the right scale for **errSum** (§3.3). Cite MV-abs-p as
“false at ratio ≍1”, not “false at ratio →∞”. Either way: do not
route anything through MV-abs-p; if defined at all for comparison,
it needs the same “premise heuristically false” docstring warning as
`AvgCharHypFour_of_isLittleO_err` (`Phase24AvgChar.lean:380-384`).

### 3.3 MV-abs-χ: absolute values inside over χ — that is `err=o`

`Σ_p φ_p⁻¹ Σ_{χ≠1} |χ(a_p⁻¹)T_p(χ)| = Σ_p φ_p⁻¹Σ_{χ≠1}|T_p(χ)|
= errSumFour k X` by definition (`errFour`, `Phase15HDBridge.lean:80-91`;
`|χ(a_p⁻¹)| ≤ 1`, equality `=1` on units). So this “absolute-inside”
variant is a **[REPACKAGING] of `err = o(main)`**, already known to
imply AvgCharHyp `[PROVED-LEAN]` (Phase 24) and heuristically false
at the strong ratio: `err_p ≥ √(m_p−m_p²)₊` whenever `ω_p ≤ φ_p`
(`sqrt_mainTermFour_sub_sq_le_errFour`, `Phase21ErrorBridge.lean:167-170`,
Parseval `Σ_χ|T_χ|² = φ·#{q≡q'} ≥ φ·ω`), `Σ√main_p/Σmain_p`
computed 11–14 and growing at truncation (Phase 21 §3.3). This is
where the `√main` proxy belongs. No new content.

### 3.4 MV-L2-p: `W(X) := Σ_{p adm≤X} |D_p|² = o(Main²/N(X))` — implication true, hypothesis [HEURISTIC-FALSE]

**The implication (prompt computation) is correct.** Cauchy–Schwarz
over `p` (real deviations `e_p = ν_p − m_p`):
`|Σ_p e_p| ≤ √(N(X)·W(X))`, i.e.
`(Σ_p e_p)² ≤ N(X)·W(X)` — Mathlib already has exactly this as
`sq_sum_le_card_mul_sum_sq` (`Mathlib/Algebra/Order/Chebyshev.lean:143`;
S3's duplicate declaration collided with it, App. A). Hence
`W = o(Main²/N)` gives `|S| ≤ √(N·o(Main²/N)) = o(Main)`.
`[SCRATCH]`-verified in the division-free squared form
`littleO_of_sq_bound` (App. A): from
`(fun X => N X * W X) =o[atTop] (fun X => (Main X)²)` and
`∀ X, (S X)² ≤ N X * W X` conclude `S =o[atTop] Main`
(via `isLittleO_iff` at `c²`, then `sq_le_sq.mp`). If the lead
formalizes MV-L2 at all, this squared/no-division shape is the right
one: the literal `Main²/N(X)` divides by `N(X)=0` in ℝ at small `X`
(junk `0`, forcing `W =o(0)` there — eventually harmless only if
`N(X) ≥ 1` eventually, i.e. admissible primes unbounded, which is
itself not unconditional for arbitrary `k`).

**The hypothesis is heuristically false — prompt computation verified.**
Poisson/Binomial model: `E|D_p|² = Var(ν_p) = m_p(1−1/φ_p) ≈ m_p`
(numeric: `E(N−λ)²/λ = 1` exactly in table §3.2; Binomial check
`Var/λ = 0.99–1.00`). Parseval says the same thing over classes:
`V_p := Σ_a (N_a − m_p)² = φ_p⁻¹Σ_{χ≠1}|T_p(χ)|² ≥ ω_p − ω_p²/φ_p ≈ ω_p`
(few collisions; `Phase21ErrorBridge.lean:217-265`,
`PHASE22_SIGNED_THEORY.md:590-600`), so RMS over classes
`√(V_p/φ_p) ≈ √m_p`, i.e. `E|D_p|² ≈ V_p/φ_p ≈ m_p` for a generic
class. Summing: `W(X) ~ Σ_p m_p = Main(X)` (prompt's “`D_p` has size
`~√main_p`” is correct as an **RMS/second-moment** statement; typical
`|D_p|` itself is `≈2m_p` for `m_p≪1`, §3.2 — the conclusion for
`Σ|D_p|²` is unaffected). Required scale is
`o(Main²/N) = o(Main · avg_p m_p)` with `avg_p m_p = Main/N → 0`
heuristically (`N ≍ c_k X/log X` admissible density vs
`Main ≍ (loglog X)^{O(1)}`; mass carried by `φ_p → ∞` primes,
Phase 21 §3.5). Natural/threshold ratio `= N/Main → ∞`.
Truncated illustration (Phase 22 §6.4, `k=36`, `X=10⁵`, `Q=10⁶`):
`N=3819`, `Main_Q≈4.3541`, threshold `Main²/N ≈ 0.00496` vs natural
`W≈Main≈4.35` — factor ≈877 already at reachable `X`, growing.

MV-L2 is also **strictly stronger** than AvgChar abstractly
(alternating `dev=±1, main=1`: AvgChar holds, `W=N=Main`,
`W/(Main²/N)=1` not `o(1)`), and no natural-scale L² bound can
substitute for signed cancellation: `ν_p≡0` gives `W=Σm_p² ≤
(max m_p)·Main ≍ Main` (Poisson scale when `m_p≤1`) yet
`S = −Main` total failure (`PHASE22_SIGNED_THEORY.md:625-633`).

**Recommendation: lead NOT formalize MV-L2 as a sufficient route.**
An `MV_L2 ⟹ AvgCharHyp` lemma is cheap (above) but its premise is
heuristically false by a divergent factor — formalizing it would be
the err=o trap again, worse (err=o also false, but MV-L2 is false by
`N/Main→∞` vs err's clipped `√`-scale). If formalized for the record,
docstring must state “premise heuristically false at Poisson scale
(`W~Main ≫ Main²/N`); logical comparison only”, mirroring
`Phase24AvgChar.lean:380-384`.

### 3.5 L² over χ, and any genuinely weaker form?

`Σ_p V_p ≈ Σ_p ω_p` (Parseval, §3.4) is at scale `≫ Main` itself:
computed truncated `V_Q/Main_Q ≈ 344–489` and Cauchy threshold
`~10⁻³` at `X=10⁵` (`PHASE22_SIGNED_THEORY.md:647-662`, six orders of
magnitude gap, truncation-independent mechanism). Any second-moment
form discards exactly the phases/signs that make the signed sum
small. **No absolute-value, L², or regrouping variant is genuinely
weaker than AvgCharHyp while implying it:** signed regroupings are
equal (§3.1), absolute/L² forms are stronger and heuristically false
(§§3.2–3.5). The only honest weakening direction is one-sidedness
(`liminf νSum/Main > 0`, i.e. `S(X) ≥ −(1−δ)Main` eventually — weaker
than two-sided `S=o(Main)`, e.g. `dev≡+m_p` satisfies it but not
AvgCharHyp); that is the already-formalized Phase-23 signed-equid
downstream form, still open, and not a mean-value gain.

## 4. k=27 formalization route — [CONFIRMED trackF] with name correction

Base-2 odd track, `k=27`. Three similarly-named theorems must not be
confused `[AUDIT]` (grep of `ProofGen/`):

| Name | Location | Statement | Usable for k=27? |
|---|---|---|---|
| `trackF_pair_mem_A` | `TrackFAnalyticDynamics.lean:183-186` | `p,q` prime, `p≠q`, `(q:ℤ)∣2^p−k`, `(p:ℤ)∣2^q−k` ⟹ `p*q ∈ A k` (any `k`) | **Yes — the route** |
| `mem_A_of_pair` | — | **does not exist** (0 grep hits in `ProofGen/`) | — |
| `mem_admissibleTwoPrimes_of_pair` | `Phase15OddSupply.lean:159-162` | `p<q` primes, `2<p`, `(p:ℤ)∣2^q−k` ⟹ `p ∈ admissibleTwoPrimes k` (one divisibility; **not** an `A`-membership theorem) | admissibility only |
| `reciprocalTwo_mem_A` | `Phase9ReciprocalOrders.lean:73-77` | `Even k`, … ⟹ `2*p*q ∈ A k` | **No** — `Even 27` false; scope trap |

Correction to the task presupposition: `Phase15OddSupply.lean` does
not contain the string `trackF_pair_mem_A` at all; it publicly imports
`TrackFAnalyticDynamics` (`:4`) and builds the supply equivalence
`reciprocalTwoPrimeSupply_iff_trackF` (`:209-281`) on top of it. The
pair→`A` theorem for odd `k` is `trackF_pair_mem_A`, giving `pq`
(no factor 2).

**Already formalized — zero new work needed.** Phase 25 S1's sole
seed in `p≤10⁶, q≤10⁷` is `(p,q)=(11213,15601)`, `n=174934013`
(`research/phase25/PHASE25_SEED27.md`), and this is exactly the
existing repo witness `gap_twenty_seven_second_witness`
(`Phase9DirectSeed.lean:125-190`): `5 ∈ A 27 ∧ 174934013 ∈ A 27`
via `trackF_pair_mem_A` with an explicit binary decomposition of
both exponents. Lead should cite/reuse it.

**Plain-decide feasibility `[SCRATCH]`** (S3, App. A; S1 estimated
sizes only): both congruences by plain `decide` (no decomposition,
no `set_option`s), primality by `norm_num`, cast pattern
`rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]; simpa [sub_eq_zero] using hpow`,
end-to-end `174934013 ∈ A 27` — exit 0, ≈11 s (import-dominated).
Sizes: exponents/moduli `11213, 15601` (binary `npow`: ~14
squarings, products `< 15601² < 2.5·10⁸`). Scales over the whole
hunt box `p≤10⁶, q≤10⁷` (≤24 squarings, products `≤10¹⁴`) by the
Phase-24 S3 precedent (`(4:ZMod 9999991)^10000000` by `decide`,
exit 0, `PHASE24_HTAD_REDTEAM.md` §4.2). Direct `decide` on
`(174934013:ℤ) ∣ 2^174934013 − 27` must **not** be used (`2^n` has
≈52.7M decimal digits; soft wall `n~10⁶`, Phase 24 §4.3/S1).

## 5. Recommended Lean package for the lead (exact shapes, `[SCRATCH]`-verified)

Placement: new Phase-25 module importing
`ProofGen.Erdos479.Phase24AvgChar`, `open Classical` retained
(`erase` instance, §1.2). All statements below were compiled in
scratch with suffix `S` (App. A); remove suffix on adoption.

```lean
/-- Double-sum (χ(q)-kernel) form of the averaged character sum:
`Σ_p Σ_q φ_p⁻¹ Σ_{χ≠1} χ(a_p⁻¹)χ(q)`. Per-prime rearrangement of
`AvgCharSumFour` (no admissibility needed for the rearrangement). -/
noncomputable def AvgCharDoubleSumFour (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, ∑ q ∈ bigPrimeDivsFour k p,
    (Nat.totient (ordFour p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p))

theorem avgCharSumFour_eq_avgCharDoubleSumFour (k : ℤ) (X : ℕ) :
    AvgCharSumFour k X = AvgCharDoubleSumFour k X
  -- per-prime calc (§1.1): mul_sum → simp only [charSumFour, Finset.mul_sum]
  -- → Finset.sum_comm → ← mul_sum; summed by sum_congr. No hp needed.

/-- **MV hypothesis (double-sum form).** WARNING: by the identity above
this is *exactly* `AvgCharHypFour` (= HTADFour) repackaged — finite-sum
commutativity only, no analytic content gained or lost. -/
def MVHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (AvgCharDoubleSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

theorem avgCharHypFour_of_mvHypFour {k : ℤ} (h : MVHypFour k) : AvgCharHypFour k :=
  h.congr_left (fun X => (avgCharSumFour_eq_avgCharDoubleSumFour k X).symm)

theorem mvHypFour_iff_avgCharHypFour (k : ℤ) : MVHypFour k ↔ AvgCharHypFour k
  -- unfold both; rw [funext (avgCharSumFour_eq_avgCharDoubleSumFour k)]
```

Checklist deltas vs Phase 24: (a) keep `erase 1` and literal
`χ(a_p⁻¹)` in the double sum — same traps as Phase 24 §5, now also
for `χ(q)` (unit cast `(q : ZMod (ordFour p))` matches
`charSumFour`'s summand verbatim); (b) do **not** prove MV-L2/MV-abs
sufficient variants without “heuristically false premise” docstrings
(§3.2/§3.4); (c) k=27 seeds cite `gap_twenty_seven_second_witness`,
never `reciprocalTwo_mem_A` (§4); (d) after formalizing:
`lake build` exit 0, zero `sorry` warnings, `#print axioms` standard
three only.

## 6. Top risk

**Top risk — repackaging mistaken for a mean-value theorem.**
`MVHypFour ⟺ AvgCharHypFour ⟺ HTADFour` is an exact finite-sum
identity (§§1–2): it cannot make the hypothesis easier, and
`MVHypFour` remains open with precisely HT-AD's analytic content
(signed cancellation across `p` and `χ≠1`, varying moduli
`d_p ≤ X/2`, `p`-dependent support `q ∣ 4^p − k` with `q` up to
`~4^X`; standard large-sieve/BV forms have the wrong shape on every
axis and are absent from Mathlib — Phase 24 audit §§2.4, 3).
Phase-25 reporting must describe the double-sum form as a normal
form exposing the `χ(q)` kernel, not as a reduction. Runner-up:
formalizing MV-abs/MV-L2 implications (both easy: triangle /
Cauchy–Schwarz, `[SCRATCH]` App. A) whose premises are heuristically
false (§§3.2–3.4) — true theorems, but vacuous as progress, exactly
the `err=o` precedent. Cheap formal traps (compile-caught):
`Finset.mul_sum` distribution order (§1.1), `.symm` direction in
`congr_left` (§2), even-k pair theorem for k=27 (§4).

## Appendix A. Scratch verification (S3, temp files; no `lake build`)

Environment: Windows, repo root, `lake env lean <file>`; files under
`C:\Users\davea\AppData\Local\Temp\opencode\phase25_s3\` (outside
repo, not deliverables). Exit 0 unless stated.

| File | Contents | Result |
|---|---|---|
| `generic.lean` | `rearrange_plain`, `rearrange_phi_outside`, `rearrange_phi_inside`, `rearrange_phi_folded` (§1.1); `#check`s for `Finset.sum_comm/mul_sum`, `IsLittleO.congr'/congr/congr_left/congr_right`, `Filter.EventuallyEq.of_eq/rfl`; six `IsLittleO` transfer idioms (§2) | exit 0, 13.7 s. First draft exit 1: `mul_assoc`/`mul_sum` order in generic calc step (§1.1) — fixed as shown |
| `project.lean` | `AvgCharDoubleSumFourS` (+inside variant `S2`), `MVHypFourS`; `perPrime_rearrange` (no hp), `avgChar_eq_double`, `avgChar_eq_double2`, `avgChar_fun_eq_double`; derivations via `congr'`, `congr_left`, `congr`; `mvHyp_iff_avgCharHyp` by `rw`; `#print axioms` | exit 0, 9.7 s. First draft exit 1: `← mul_assoc` before second `mul_sum` in per-prime step — replaced by `simp only [charSumFour, Finset.mul_sum]`. Axioms: `[propext, choice, Quot.sound]` for all four printed theorems (no `sorryAx`; `choice` is `Classical.choice` printed short under `open Classical` — verified in `axiomname2.lean`: `open Classical; #print axioms Classical.choice` → `[choice]`) |
| `l2abs.lean` | `sq_sum_le_card_mul_sum_sq_S3` (Cauchy–Schwarz, `f=1`); `littleO_of_abs_bound` (MV-abs ⇒ signed, §3.2); `littleO_of_sq_bound` (squared MV-L2 ⇒ signed, §3.4) | exit 0. First draft: name collision — Mathlib already declares `sq_sum_le_card_mul_sum_sq` (`Algebra/Order/Chebyshev.lean:143`), which the lead should use directly; abs-lemma `positivity` side goal fixed via explicit `norm_nonneg` bound |
| `k27.lean` | `#check @trackF_pair_mem_A`, `@mem_admissibleTwoPrimes_of_pair`, `gap_twenty_seven_second_witness`; plain `decide`es `(2:ZMod 15601)^11213=27`, `(2:ZMod 11213)^15601=27`; primes by `norm_num`; end-to-end `174934013 ∈ A 27` via `trackF_pair_mem_A` | exit 0, ≈11 s (first draft exit 1: `gap_twenty_seven_second_witness` unknown under only `Phase15OddSupply` import — it lives in `Phase9DirectSeed`, added). `#print axioms trackF_pair_mem_A` → `[propext, Classical.choice, Quot.sound]` |

Poisson/Binomial numerics (§3.2 table): Python, exact truncated
Poisson sums (`E|N−λ|`, `E(N−λ)²`; `ED²/λ = 1.0000` at all tabulated
λ) and exact `Binomial(ω,1/φ)` mean-absolute/variance
(`(ω,φ)=(10,10⁴)`: λ=0.001, `E|D|/λ=1.998`, `Var/λ=1.000`;
`(20,1000)`: 1.960/0.999; `(10,20)`: 1.197/0.950);
aggregate `N=3819, Main=4.3541` illustration:
`Main²/N = 0.004964`, natural `W/Main²/N⁻¹`-ratio `= N/Main = 877.1`.

## Appendix B. Sources

- Repo definitions/identities: `Phase24AvgChar.lean:282-314`
  (`AvgCharSumFour/Hyp`, summed cast identity), `:330-342` (HT-AD iff),
  `:380-390` (err corollaries + warning precedent),
  `:35-39` (per-prime `(ν−m:ℂ)` identity);
  `Phase15HDBridge.lean:44-95` (`admLeFour`, `ordFour`, `discLogFour`,
  `bigPrimeDivsFour`, `charSumFour`, `errFour`, `mainFour`),
  `:108-110` (`mem_admLeFour_iff`).
- Parseval/err obstruction: `Phase21ErrorBridge.lean:158-170`
  (`sqrt_mainTermFour_sub_sq_le_errFour`), `:217-265` (Parseval);
  `research/phase21/PHASE21_EQUIDISTRIBUTION_AUDIT.md` §3.3 (DevRatio
  1.07–1.61, L2Ratio, `Σ√main/Main` 11–14) and §3.5 (finite-φ bucket).
- Variance/L² insufficiency + Poisson signed heuristic:
  `research/phase22/PHASE22_SIGNED_THEORY.md:590-678` (§6.2–6.5;
  countermodel `ν≡0`, threshold table `V_Q/Main_Q≈344–489`).
- Prior strength audits: `research/phase24/PHASE24_AVGCHAR_AUDIT.md`
  §§1–3 (MV-exp regrouping, Mathlib absence), §2.2 (alternating
  countermodel; `Σ√main` phrasing corrected in §3.2 here);
  `research/phase24/PHASE24_HTAD_REDTEAM.md` §§1–2, 4.2–4.3;
  `research/phase23/PHASE23_HTAD_AUDIT.md:283-319`.
- Mathlib (pinned): `Analysis/Asymptotics/Basic.lean:199-228`
  (`isLittleO_congr`, `IsLittleO.congr'/congr/congr_left/congr_right`),
  `Algebra/BigOperators/Ring/Finset.lean:59-63` (`sum_mul`, `mul_sum`),
  `Finset.sum_comm` (signature App. A), `Algebra/Order/Chebyshev.lean:143`
  (`sq_sum_le_card_mul_sum_sq`).
- k=27: `TrackFAnalyticDynamics.lean:177-186` (`TrackFPairHypothesis`,
  `trackF_pair_mem_A`), `Phase15OddSupply.lean:4,159-162,209`
  (import, `mem_admissibleTwoPrimes_of_pair`, supply iff),
  `Phase9ReciprocalOrders.lean:73-77` (`reciprocalTwo_mem_A`, even k),
  `Phase9DirectSeed.lean:123-190` (`gap_twenty_seven_second_witness`),
  `research/phase25/PHASE25_SEED27.md` (S1 hunt: sole seed
  `(11213,15601)`, formalization sizes).

*End of audit.*
