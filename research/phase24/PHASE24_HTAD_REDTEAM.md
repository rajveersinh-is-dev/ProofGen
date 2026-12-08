# Phase 24 (S3) — HT-AD ⟺ Averaged-Character Equivalence: Red-Team Audit

**Scope.** Audit of the Phase-24 plan to (a) formalize a ℂ-valued averaged
character sum `AvgCharSumFour`, (b) prove `HTADFour ⟺ AvgCharHypFour` via the
summed orthogonality identity, (c) derive signed/infinite chains from
`AvgCharHypFour`, and (d) certify k=36 seeds `n = 2pq`.

**Deliverable.** This file only. No repo Lean file was edited and no
`lake build` was run. Scratch checks (allowed) were run with
`lake env lean <tempfile>` against the current tree (details Appendix A);
they verify formalization patterns, they are not repo theorems. The lead
must still run `lake build` + `#print axioms` after formalizing
(`AGENTS.md` §3–4).

**Labels.** `[CONFIRMED]` = claim survives, with evidence;
`[SCOPE ERROR]` = claim true only in a narrower scope than stated;
`[FALSE]` = claim refuted. `[PROVED-LEAN]` = already kernel-checked in repo;
`[SCRATCH]` = compiled by S3 in a temp file (Appendix A), not in repo;
`[AUDIT]` = read/grep of repo or pinned Mathlib (v4.36.0).

## 0. Executive verdict

| # | Item | Verdict |
|---|---|---|
| 1 | Per-prime identity `(ν−main : ℂ) = φ⁻¹ Σ_{χ≠1} χ(a⁻¹)·T_χ`, `χ(a⁻¹) = conj(χ(a))`, summed cast identity | **[CONFIRMED]** — sign is `+`, direction is `a⁻¹` (equivalently `conj χ(a)`), both already proved inside Phase 15/23 (`hdiffC`). Two mandatory guards: use `χ(a⁻¹)` literally, not `χ(a)` (wrong direction counts `q ≡ a⁻¹`); sum over `admLeFour` with `χ=1` erased. The per-prime identity is machine-proved but *not exported* as a lemma — extraction refactor required (no new math) |
| 2 | `IsLittleO` transfer ℝ↔ℂ via `‖((x:ℝ):ℂ)‖ = ‖x‖`; `mainFour = 0` junk | **[CONFIRMED]** — both directions, no nonnegativity, no eventual positivity, no division needed. Correct lemma name is `Complex.norm_real` (`Complex.norm_ofReal` does not exist; generic `RCLike.norm_ofReal` gives `|r|`). `mainFour_nonneg` is *not* needed for the transfer (only downstream) |
| 3 | `AvgCharHyp` strictly weaker than `err = o(main)` | **[CONFIRMED] as abstract sequence hypotheses; [SCOPE ERROR] if read as actual Erdős data.** Explicit alternating countermodel below (§3): `errSum/Main ≡ 1` but signed sum bounded. `err=o ⟹ AvgChar` is already proved. But `HTAD ⟺ AvgChar` is a *repackaging* (exact function equality): AvgCharHyp is exactly as strong as HTAD, neither weaker nor easier |
| 4 | k=36 seeds: direct `decide` on `(n:ℤ) ∣ 2^n − 36` vs pair-theorem route via `(4:ZMod q)^p = 36`, exponents ≤ 10⁷ | **[CONFIRMED] pair route — use it.** Kernel `decide` on ZMod powers with exponents 999983 and 10⁷ (moduli ≤ 10⁷) compiles in import-noise time `[SCRATCH]`; primality by `norm_num` at 999983 and 9999991 also fine; full pair proof for a real seed (21338 ∈ A 36) compiled `[SCRATCH]`. Direct route: **[SCOPE ERROR] at “~10⁶ hard wall”** — soft wall (needs `set_option`s even at n=21338; repo proved n=395819); *hard* wall is hunt-max `n ≤ 2·10¹³` (2^n needs ≈2.5 TB) |

**Top risk (§6).** Not formal, but interpretive: `HTAD ⟺ AvgChar` proves
*no analytic content* — the averaged cancellation is still entirely inside
`AvgCharHyp`. If Phase 24 reports this equivalence as progress toward
*proving* HT-AD, that is an overclaim. The nearest formal trap is the
`χ(a)` vs `χ(a⁻¹)` direction (§1.3).

## 1. Sign, direction, conj vs inverse, summed identity — [CONFIRMED]

Notation (base 4; base 2 identical in shape): `d = ordFour p`,
`a = (discLogFour k p : ZMod d)`, `φ = Nat.totient d`,
`T_χ = charSumFour k p χ = Σ_{q ∈ bigPrimeDivsFour} χ(q)`
(`Phase15HDBridge.lean:71-73`), `main_p = ω/φ` (`:76-77`).

### 1.1 The per-prime identity is already in the repo (sign +)

`hdiffC` inside `abs_nuFour_sub_mainTermFour_le_errFour`
(`Phase23HTAD.lean:138-144`; twin at `Phase15HDBridge.lean:299-305`) states
and proves, `push_cast; rw [hnu_eq, hcast_main]; ring`:

```
(((ν_p : ℝ) − main_p : ℝ) : ℂ)
  = (φ : ℂ)⁻¹ * Σ_{χ ∈ univ.erase 1} χ(a⁻¹) * T_χ.          (★)
```

The sign is `+`: `ν = main + φ⁻¹Σ_{χ≠1}(…)`, derived from `hsum_id`
(`Phase23HTAD.lean:67-90`, via `DirichletCharacter.sum_char_inv_mul_char_eq ℂ haunit _`,
`:46-52`) after splitting off the principal term `χ=1`
(`hmainχ`, `:95-98`, giving `ω`) and dividing by `φ`
(`hnu_eq`, `:103-114`). There is no minus sign to get wrong *if* the lead
copies (★) verbatim. Paper form (Phase 22 eq. (1),
`research/phase22/PHASE22_SIGNED_THEORY.md:81-82`) writes the same summand
as `χ̄(a_p)·T_p(χ)` — see §1.2 for why `χ(a⁻¹)` is the right Lean spelling.

**Extraction warning.** (★) is proved *inside* two duplicated proof bodies
(Phase 15 and Phase 23) and then immediately consumed by a norm estimate;
it is not a standalone lemma `[AUDIT]`. The lead must extract it once
(e.g. `nuFour_sub_mainTermFour_cast_eq`), ideally refactoring the Phase 23
proof to derive `abs_…_le_errFour` from it — not triplicating the ~100-line
block a third time. No new mathematics is involved.

### 1.2 `χ(a⁻¹) = conj(χ(a))` — true on units, and `a` is a unit

Under admissibility `gcd(a_p, d_p) = 1`
(`discLogFour_coprime`, `Phase15HDBridge.lean:143-147`), so
`IsUnit (a : ZMod d)` (`Phase23HTAD.lean:39-40`, `ZMod.isUnit_iff_coprime`),
with `haveI : NeZero d` installed at `:38` (needed to apply
`sum_char_inv_mul_char_eq`, which carries `[NeZero n]` `[SCRATCH #check]`).
For a unit `a`, Phase 21's `hconj` pattern
(`Phase21ErrorBridge.lean:178-194`) proves
`(starRingEnd ℂ)(χ a) = χ a⁻¹`: norm 1 from
`DirichletCharacter.unit_norm_eq_one` (Mathlib `Bounds.lean:35`), then
`χ a · conj(χ a) = 1` and `χ a⁻¹ · χ a = 1` (`← map_mul`,
`ZMod.inv_mul_of_unit`), closed by `eq_inv_of_mul_eq_one_left` twice.
`[SCRATCH]` generalized `hconj_gen` compiled (exit 0, App. A), so
`χ(a⁻¹) = conj(χ(a)) = (χ a)⁻¹` is available in both spellings.

**Recommendation.** Define `AvgCharSumFour` with the literal `χ(a⁻¹)`
spelling of (★). Then the summed identity needs *no* conj lemma at all.
Defining it with `conj (χ a)` (paper `χ̄`) forces a per-prime `hconj`
rewrite (unit proof each time) for zero benefit. Off admissibility the two
spellings can differ (junk inverse in a composite `ZMod`), which is one
more reason the sum must range over admissible primes only (§1.4).

### 1.3 Direction trap: `χ(a)` instead of `χ(a⁻¹)` is FALSE

Orthogonality `∑_χ χ(a⁻¹)χ(b) = φ` if `a = b` else `0`
(`Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:82-84`)
counts hits `b = a`. Replacing `a⁻¹` by `a` counts `b = a⁻¹` instead.
Toy discriminator `[COMPUTED]` (mod 5, characters via `2^e`, `a=3`,
residues `[2,2,4]`, so `ν=0`, `main=3/4`):

```
χ(a⁻¹)·T sum / φ = −0.75   = ν − main   ✓
conj(χ(a))·T sum / φ = −0.75             ✓ (equal on units)
χ(a)·T  sum / φ   = +1.25               ✗  (= #{q≡a⁻¹} − main = 2 − 3/4)
```

A wrong-direction definition still *looks* like an equidistribution sum
and fails only when matched against (★) — compilation of the identity
proof catches it, but only if the lead actually attempts the identity
against `hdiffC` rather than re-deriving a parallel (wrong) hit count.

### 1.4 Summed identity over `admLeFour` — cast algebra only

With `AvgCharSumFour k X := Σ_{p ∈ admLeFour k X} (φ_p:ℂ)⁻¹ Σ_{χ≠1} χ(a_p⁻¹) T_χ`:

```
((nuSumFour k X − mainFour k X : ℝ) : ℂ)
  = Σ_p (((ν_p : ℝ) − main_p : ℝ) : ℂ)     [unfold; push_cast; ← Finset.sum_sub_distrib]
  = AvgCharSumFour k X                    [Finset.sum_congr + (★) per p]
```

Admissibility per summand comes from `mem_admLeFour_iff`
(`Phase15HDBridge.lean:108-110`), exactly as in existing summed proofs.
`[SCRATCH]` `summed_cast_of_perPrime` (per-prime identity as hypothesis)
compiled exit 0 (App. A). Traps found by that scratch run, all cheap:

- **`Finset.univ.erase 1` needs `DecidableEq (DirichletCharacter ℂ d)`.**
  Without the repo's `open Classical` (`Phase23HTAD.lean:31`) the statement
  fails to elaborate (`synthInstanceFailed` in S3's first scratch attempt).
  Keep `open Classical` in the new module.
- **χ=1 must be erased.** Including it turns `ν − main` into `ν`
  (the `hmainχ` term is `ω`, not `0`).
- **Restrict to `admLeFour`, not `Icc 0 X`.** Off admissibility `discLogFour`
  is junk `0`, `ordFour` may be `0` (`φ=0`, and `NeZero d` unavailable), and
  (★) is not claimed.

## 2. `IsLittleO` transfer ℝ↔ℂ — [CONFIRMED]

Planned forms: `HTADFour k := IsLittleO atTop (fun X => nuSumFour k X − mainFour k X) (mainFour k)`
(`Phase23HTAD.lean:306-307`, ℝ-valued) and
`AvgCharHypFour k := IsLittleO atTop (AvgCharSumFour k) (fun X => ((mainFour k X : ℝ) : ℂ))`
(ℂ-valued). Given §1.4's *pointwise function equality*
`AvgCharSumFour k X = ((nuSum−main : ℝ):ℂ)`, the equivalence reduces to:
for `f g : ℕ → ℝ`, `IsLittleO atTop (↑∘f) (↑∘g) ↔ IsLittleO atTop f g`.
Proof is two applications of `IsLittleO.of_bound`/`IsLittleO.bound` with
`‖((x:ℝ):ℂ)‖ = ‖x‖` rewritten on both sides. `[SCRATCH]`
`isLittleO_complex_iff` and the project-shaped `htadFour_iff_complex`
both compiled exit 0 (App. A).

Details that matter:

- **Lemma name.** `Complex.norm_real (r : ℝ) : ‖(r : ℂ)‖ = ‖r‖`
  (Mathlib `Analysis/Complex/Norm.lean:107`; already used at
  `Phase23HTAD.lean:161`). `Complex.norm_ofReal` **does not exist**
  (`unknownIdentifier` in scratch). The generic `RCLike.norm_ofReal`
  exists but concludes `‖(r:K)‖ = |r|`, needing an extra
  `Real.norm_eq_abs` — usable, inferior. Do not write `norm_ofReal`
  unqualified expecting the ℂ lemma.
- **No nonnegativity needed.** The scratch lemma assumes nothing about
  `f, g`. `mainFour_nonneg` (`Phase15HDBridge.lean:422-424`, ∀X
  unconditional) is needed only *downstream* (`HTAD ⟹ signed`,
  `Phase23HTAD.lean:320-321`), not for the transfer. Do not add an
  eventual-positivity hypothesis to the equivalence.
- **`mainFour k X = 0` junk is harmless.** This happens for small `X`
  (empty admissible sum) and is exactly why ratio formulations are traps
  (Phase 23 S3 audit §1.3); the `IsLittleO` bound form multiplies by
  `‖main‖` instead of dividing, and the transfer proof never divides.
  At `main = 0` both sides' bounds read `‖diff‖ ≤ 0` eventually — the
  statements remain identical under the norm cast, zeros included.
- **Elaboration shape.** Write the denominator as
  `fun X => ((mainFour k X : ℝ) : ℂ)` explicitly; rely on §1.4's
  `funext`-equality to rewrite `AvgCharSumFour k` to cast form, rather
  than hoping a coercion of functions elaborates to the same lambda.

## 3. Is `AvgCharHyp` strictly weaker than `err = o(main)`? — [CONFIRMED abstractly; SCOPE ERROR for actual data]

### 3.1 The abstract separation (countermodel)

Consider abstract per-stage data indexed by the admissible primes
(enumerated `j = 1, 2, …`), with **no realizability claim** in the actual
`4^p − k` problem:

| stage parity | `main_j` | `err_j` | `dev_j = ν_j − main_j` | `ν_j` |
|---|---|---|---|---|
| odd `j` | 1 | 1 | `+1` | 2 |
| even `j` | 1 | 1 | `−1` | 0 |

This respects every constraint the squeeze proof uses: `main_j ≥ 0`,
`ν_j ∈ ℤ_{≥0}`, and `|dev_j| = err_j` (saturated). Cumulative sums at
stage count `N` (i.e. at `X` with `N(X) → ∞` admissible stages):

```
Main_N = N,   Err_N = N,   Signed_N = Σ dev_j ∈ {0, 1}  (|Signed_N| ≤ 1).
```

- `AvgCharHyp/HTAD` **holds**: `|Signed_N| ≤ 1 ≤ ε·N` eventually for every
  `ε > 0`, i.e. `Signed = o(Main)`; ℂ-cast identical by §2.
- `err = o(main)` **fails**: `Err_N/Main_N ≡ 1`; at `ε = 1/2` the bound
  `Err ≤ (1/2)Main` is `N ≤ N/2`, false for all `N ≥ 1`.

Converse direction `err=o ⟹ AvgChar` is a theorem (Phase 23:
`HTADFour_of_isLittleO_err`, `Phase23HTAD.lean:384-391`, via
`abs_nuSumFour_sub_mainFour_le_errSumFour` + `trans_isLittleO`), and §2
transfers it to AvgChar. So as *hypotheses on sequences satisfying the
definitional relations used above*, `err=o` is strictly stronger:
cancellation across `p` (here perfect alternation) is exactly what the
`err` sum destroys. This is the Phase 23 S3 countermodel
(`PHASE23_HTAD_AUDIT.md:292-300`) restated with `|dev| = err` saturated.

### 3.2 Scope limits — where the claim becomes a SCOPE ERROR

1. **The model is not actual data.** Realizability of `main=err=1`,
   `ν ∈ {0,2}` alternating, by prime divisors of some `4^p − k` is neither
   claimed nor needed for the logical separation. The statement “for
   actual `k`, `AvgCharHypFour k` holds but `err=o` fails” is **open**
   (heuristically expected: `err=o` heuristically *false* by Parseval
   `err_p ≳ √(main_p − main_p²)` with `main_p ≪ 1` typically —
   `Phase21ErrorBridge.lean:167-170`, `PHASE21_ERROR_AUDIT.md` §5 —
   while HT-AD/AvgChar is heuristically true at Poisson scale
   `Σ dev ≍ √Main ≪ Main`; `PHASE23_HTAD_AUDIT.md:302-319`). Label it
   heuristic, never as a corollary of §3.1.
2. **AvgCharHyp is not weaker than HTAD.** §1+§2 give an *equality* of
   functions and norms, hence `AvgCharHypFour k ⟺ HTADFour k` for every
   `k`. The equivalence is a repackaging that exposes the character-sum
   shape for analytic attacks; it weakens nothing. Any Phase-24 prose
   presenting `AvgCharHyp` as a *new, weaker* hypothesis than HTAD is a
   scope error; presenting it as weaker than `err=o` is correct only via
   Phase 23's already-proved strictness above.

## 4. k=36 seed certification: pair route vs direct decide — [CONFIRMED pair route]

Target form: `n = 2pq ∈ A 36`, `A k = {n > 0 : (n:ℤ) ∣ 2^n − k}`
(`Statement.lean:34-35`), hunt bounds `p ≤ 10⁶`, `q ≤ 10⁷`.

### 4.1 The pair theorem and its exact inputs

`reciprocalTwo_mem_A` (`Phase9ReciprocalOrders.lean:73-77`): for even `k`,
distinct primes `p q > 2`, `(p:ℤ) ∣ 2^(2q) − k` and `(q:ℤ) ∣ 2^(2p) − k`
give `2pq ∈ A k`. For `k = 36` the two divisibilities are the ZMod
congruences `(2:ZMod p)^(2q) = 36`, `(2:ZMod q)^(2p) = 36`, i.e.
`(4:ZMod p)^q = 36` and `(4:ZMod q)^p = 36` (since `2^(2q) = 4^q`).
Conversion ZMod→dvd: repo pattern
`rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]; simpa [sub_eq_zero] using hpow`
(`Phase9DirectSeed.lean:325-328`).

**Caveat (hunt contract).** The pair route needs the *pair* congruences,
which the hunt must certify directly (powmod both ways, as Phase 23's
seed hunt did for −3). A bare certificate `2^(2pq) ≡ 36 (mod 2pq)` does
**not** by itself give `(4^q)^p ≡ 36 ⟹ 4^q ≡ 36 (mod p)` (p-th roots are
not unique mod `p`); do not assume pair inputs follow from the
`n`-condition. If a k=36 element were found only in `n`-condition or
product-compensation form, the pair route would not apply (fall back to
direct decide if small, or the Phase-10 multi-prime criteria).

### 4.2 Scratch evidence `[SCRATCH]` (App. A)

All with `import ProofGen.Erdos479.Phase23HTAD`, via `lake env lean`:

- `(2:ZMod 131)^7 = −3 := by decide` — exit 0 (prompt's small case ✓).
- `(4:ZMod 9999991)^999983 = 2421643 := by decide` (exponent ≈10⁶,
  modulus ≈10⁷; residue computed independently by Python `pow`) — exit 0.
- `(4:ZMod 9999991)^10000000 = 1048576` and
  `(4:ZMod 999983)^10000000 = 760185`, both `by decide` — exit 0.
  Wall times 9.4–10.5 s for every file including the trivial baseline,
  i.e. dominated by loading Phase-23 oleans; the kernel `decide` work
  (binary `npow`: ≈20–24 squarings/multiplications of numbers
  `< modulus² ≤ 10¹⁴`) is negligible at hunt scale.
- `Nat.Prime 999983` and `Nat.Prime 9999991` by `norm_num` — exit 0
  (primality is not a bottleneck at either bound).
- **End-to-end pair proof:** `21338 ∈ A 36` via
  `reciprocalTwo_mem_A` with `p=47, q=227`, both ZMod congruences by
  `decide`, primality by `norm_num` — exit 0, no `set_option`s.
  (First attempt using `push_cast` failed instructively: simp evaluated
  the small power `(2:ZMod 227)^94` into a raw numeral and destroyed the
  rewrite pattern. Use the `Int.cast_sub/Int.cast_pow` pattern above;
  it also avoids threshold warnings on larger exponents.)

### 4.3 Direct route: soft wall at ~10⁶, hard wall at hunt max

Direct form `⟨by norm_num, by decide⟩ : 21338 ∈ A 36` **fails** without
options (`exponent 21338 exceeds the threshold 256 … maximum recursion
depth`), and succeeds with
`set_option exponentiation.threshold 1000000` +
`set_option maxRecDepth 100000` `[SCRATCH]` — the same options decorating
every Phase 23 witness (`Phase23HTAD.lean:475-498`, proving n up to
395819). So “infeasible for n > ~10⁶” is a *soft* practical wall (bit
size `n`, recursion depth, elaborator thresholds), not a cliff; the
prompt's phrasing is a scope overstatement at that scale. At hunt max,
however, it is absolute: `n = 2pq ≤ 2·10⁶·10⁷ = 2·10¹³`, and `2^n` has
`n+1` bits ≈ `2.5·10¹²` bytes — no kernel representation fits in RAM,
binary `npow` notwithstanding (it compresses exponent *depth*, not
output size). ZMod pow output stays ≤24 bits throughout.

**Recommendation.** Lead should use the **pair route for all k=36 seeds**,
uniformly: `norm_num` primality, two ZMod `decide`s, cast conversion per
§4.1, `reciprocalTwo_mem_A`. Reserve direct `decide` (with both
`set_option`s) only as a cross-check for small seeds if desired.

## 5. Recommended Lean package for the lead (exact shapes)

```lean
/-- ℂ-valued averaged signed character sum (base 4). Literal `χ(a⁻¹)`
spelling of the Phase-23 `hdiffC` identity; `χ=1` erased, admissible only. -/
def AvgCharSumFour (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, (Nat.totient (ordFour p) : ℂ)⁻¹ *
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
      χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ

/-- Extracted per-prime identity (★) — refactor of `hdiffC`,
`Phase23HTAD.lean:138-144`; needs `haveI : NeZero (ordFour p)` from
`ordFour_pos_of_mem_admFour`. Base-2 analogue likewise. -/
theorem nuFour_sub_mainTermFour_cast_eq {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ) = …(★ RHS)…

/-- Summed identity: cast of the real difference = AvgCharSumFour.
Proof: unfold/push_cast/`Finset.sum_sub_distrib` + `Finset.sum_congr` +
identity above (`mem_admLeFour_iff.mp hp |>.2`). -/
theorem cast_nuSumFour_sub_mainFour_eq_avgCharSumFour (k : ℤ) (X : ℕ) :
    ((nuSumFour k X - mainFour k X : ℝ) : ℂ) = AvgCharSumFour k X

/-- Denominator cast explicitly. Never define via conj or χ(a). -/
def AvgCharHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (AvgCharSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

theorem htadFour_iff_avgCharHypFour {k : ℤ} :
    HTADFour k ↔ AvgCharHypFour k
  -- funext (summed identity) + two-way Complex.norm_real transfer (§2).

-- Then chains are one-liners reusing Phase 23:
-- signedEquidHypFour_of_HTAD (Phase23HTAD.lean:314),
-- solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour (:405).
```

Keep `open Classical` (for `Finset.erase`, §1.4). If the Two track is also
wanted, duplicate with `ordTwo/discLogTwo/charSumTwo/admLeTwo` — same
proofs, no new ideas.

## 6. Top risk and checklist

**Top risk — repackaging mistaken for progress.** `HTADFour ⟺ AvgCharHypFour`
is an exact identity (§§1–2): it cannot make the hypothesis easier, and
`AvgCharHypFour` remains open with precisely HT-AD's analytic content
(averaged cancellation across `p` and `χ≠1`, varying moduli `d_p`).
Phase-24 reporting must describe it as a *normal form* for future analytic
work, not as a reduction in strength. (Runner-up formal trap:
`χ(a)` for `χ(a⁻¹)`, §1.3 — caught by compilation against (★) if attempted.)

Checklist for the lead's formalization:

1. Spell summand `χ(((discLogFour k p:ℕ):ZMod (ordFour p))⁻¹)`, factor
   `(totient:ℂ)⁻¹` outside, `erase 1`, index `admLeFour k X` only.
2. Extract (★) as a lemma; derive existing abs bound from it; do not
   copy the Phase 15/23 block a third time.
3. `open Classical` for `Finset.univ.erase` decidability.
4. Transfer via `Complex.norm_real` (not `norm_ofReal`); no positivity
   side-hypotheses in the iff.
5. k=36 seeds via pair route (§4.2 pattern); hunt must certify both
   pair congruences, not only the `n`-condition.
6. After formalizing: `lake build` exit 0, zero `sorry` warnings,
   `#print axioms` on new theorems (standard three only).

## Appendix A. Scratch verification (S3, temp files, exit 0 unless stated)

Environment: Windows, repo root, `lake env lean <file>`;
files under `C:\Users\davea\AppData\Local\Temp\opencode\` (outside repo,
not deliverables). No `lake build` was run.

| File | Contents | Result |
|---|---|---|
| `phase24_s3_transfer.lean` | `hconj_gen` (`conj χa = χa⁻¹` on units, Phase-21 pattern); `summed_cast_of_perPrime` (§1.4 given (★)); `isLittleO_complex_iff` + `htadFour_iff_complex` (§2); `#check`s | exit 0, 11.7 s. First run exit 1 exposed: `Complex.norm_ofReal` unknown; `DecidableEq (DirichletCharacter…)` synth failure without `open Classical`; cast-of-subtraction `push_cast` mismatch (fixed by `push_cast at h`) — all incorporated above |
| `phase24_s3_zmod_small.lean` | `(2:ZMod 131)^7 = −3` by decide; `Prime 131`, `Prime 999983` by norm_num | exit 0, 10.5 s |
| `phase24_s3_zmod_large1.lean` | `(4:ZMod 9999991)^999983 = 2421643` by decide | exit 0, 10.5 s |
| `phase24_s3_zmod_large2.lean` | `(4:ZMod 9999991)^10000000`, `(4:ZMod 999983)^10000000` by decide; `Prime 9999991` by norm_num | exit 0, 9.4 s |
| `phase24_s3_pair36.lean` | End-to-end `21338 ∈ A 36` via `reciprocalTwo_mem_A` (47, 227), §4.1 cast pattern | exit 0, 9.8 s (first `push_cast` version exit 1, §4.2) |
| `phase24_s3_direct36.lean` | Direct `21338 ∈ A 36 := ⟨_, by decide⟩` | exit 1 without options (threshold/maxRecDepth); exit 0 with both `set_option`s (Phase-23 idiom) |

Residues for the large ZMod tests computed independently in Python
(`pow(4, 999983, 9999991) = 2421643`, `pow(4, 10**7, 9999991) = 1048576`,
`pow(4, 10**7, 999983) = 760185`); Lean kernel recomputes them by
`decide` — that recomputation, not the Python value, is the evidence.
Toy direction test §1.3 and countermodel §3.1 also Python-checked
(§§1.3, 3.1 values reproduced exactly).

## Appendix B. Sources

- Per-prime identity infrastructure: `ProofGen/Erdos479/Phase23HTAD.lean:33-162`
  (esp. `hdiffC :138-144`), `Phase15HDBridge.lean:71-95, 108-110, 143-147, 162-176, 194-324, 422-436`.
- conj/inverse pattern: `Phase21ErrorBridge.lean:167-194` (`hconj`), Parseval context `:158-170`.
- HTAD def/chains: `Phase23HTAD.lean:304-323, 337-399, 403-437`.
- Realizability/heuristic status of `err=o` vs HT-AD:
  `research/phase21/PHASE21_ERROR_AUDIT.md` §5; `research/phase23/PHASE23_HTAD_AUDIT.md:281-319`;
  paper signed identity `research/phase22/PHASE22_SIGNED_THEORY.md:80-92`.
- Mathlib: `DirichletCharacter/Orthogonality.lean:82-84`,
  `DirichletCharacter/Bounds.lean:35`,
  `Analysis/Complex/Norm.lean:107` (`Complex.norm_real`),
  `Analysis/RCLike/Basic.lean:247` (`RCLike.norm_ofReal`, `|r|` form).
- Pair route: `Phase9ReciprocalOrders.lean:73-77` (`reciprocalTwo_mem_A`);
  cast pattern `Phase9DirectSeed.lean:325-328`;
  direct-witness `set_option` idiom `Phase23HTAD.lean:471-498`;
  `A` definition `Statement.lean:34-35`.

*End of audit.*
