# DEEPSEEK_TRIAL_AUDIT — WALL_KUMMER3 cross-check

**Scope:** bounded read-only audit of `research/wave13/WALL_KUMMER3.md` against
the actual Lean sources in `ProofGen/Erdos479/`. **Research only:** no Lean or
lake command was run, and no Lean file was edited. Erdős 479 is **OPEN**.

**Tree-state caveat (important).** At HEAD `d31fe89`, `git status --short` shows
`?? ProofGen/Erdos479/Phase254MkInstances.lean` (and
`?? ProofGen/Erdos479/Phase254MainDivergesNeg.lean`). Thus Phase 254 is on disk
but is **not tracked in commit `d31fe89`** and was not part of the quoted
19192-job build / 26933-declaration axiom audit. It implements the memo's W1
target. This affects the status wording of claims 1 and 2 below.

---

## 1. W1: N1 converse via T-sq at `(1,3)`, G6 descent, and the norm trick

**Verdict: CORRECT** (all ingredients exist with the stated statements; the full
chain is also implemented in the untracked `Phase254MkInstances.lean`, which I
could read but not compile-check).

**Evidence**
- `ProofGen/Erdos479/Phase71SquareTests.lean:2296`:
  `theorem exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond {m n : ℕ}`
  gives `(∃ x : Fcyc m n k, x^2 = algebraMap ℚ (Fcyc m n k) a) ↔
  (quadDisc (sqfInt a)).natAbs ∣ 2 * Nat.lcm m n`; at `(m,n)=(1,3)` the divisor
  is `6`, as the memo states. Supporting lemmas at the cited lines:
  `quadDisc_natAbs` (`Phase71SquareTests.lean:1301`),
  `sqfInt_ne_zero` (`:1152`), `sqfInt_squarefree` (`:1159`).
- `ProofGen/Erdos479/Phase95SubfieldBridge.lean:250`:
  `theorem not_exists_pow_k_fcyc {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) ...`
  is the G6 descent, proved via `exists_pow_eq_of_cyclotomic`
  (`Phase62Injectivity.lean:26`), called at `Phase95SubfieldBridge.lean:257`.
- Tower/D1 anchors used by W1:
  `finrank_adjoin_prime_pow_order` (`Phase65Assembly2.lean:98`),
  `betaMk_pow_two_mul` (`Phase95SubfieldBridge.lean:152`),
  `adjoin_betaMk_eq_top` (`Phase95SubfieldBridge.lean:171`),
  `finrank_Mk_over_Fcyc_three_le237` (`Phase253OrbitDensityZero.lean:87`),
  `finrank_fcyc` (used at `Phase253OrbitDensityZero.lean:106–108`).
- Norm trick and full W1 chain exist verbatim on disk in the untracked
  `Phase254MkInstances.lean`:
  `not_exists_sq_fcyc13_of_sqfInt237` (`:74`),
  `finrank_adjoin_betaMk_sq237` (`:92`),
  `not_exists_sq_adjoin_betaMk_sq237` (`:125`, norm computation at `:161–167`
  using `Algebra.norm_algebraMap`),
  `finrank_Mk_over_adjoin_betaMk_sq237` (`:183`),
  `finrank_Mk_three_eq_twelve_of237` (`:290`),
  `finrank_Mk_three_eq_twelve_iff237` (`:325`).
- Note: the tracked file `Phase253OrbitDensityZero.lean:41–50` still documents
  the converse as open; that is accurate for HEAD `d31fe89` but superseded on
  disk by the untracked Phase 254 file.

**One-line justification:** Every cited anchor theorem exists at the cited line
with the stated content, and the proposed norm-trick chain is written out in
untracked `Phase254MkInstances.lean`; only compilation/axiom verification is
missing because machine Lean/lake checks were out of scope.

---

## 2. Claim `[Mk 3 6] = [Mk 3 10] = 12`

**Verdict: INCORRECT as a claim about the current working tree (stale); CORRECT
for the tracked HEAD `d31fe89`.** The memo's §0.1 says `[Mk 3 6] = [Mk 3 10] = 12`
"is **not** yet a declaration (grep: no `finrank_Mk_three_six/ten`)". The exact
names differ, and on disk both declarations now exist.

**Evidence**
- `ProofGen/Erdos479/Phase254MkInstances.lean:366`:
  `theorem finrank_Mk_three_six254 : Module.finrank ℚ (Mk 3 (6 : ℤ)) = 12`.
- `ProofGen/Erdos479/Phase254MkInstances.lean:384`:
  `theorem finrank_Mk_three_ten254 : Module.finrank ℚ (Mk 3 (10 : ℤ)) = 12`.
- These are reachable from `finrank_Mk_three_eq_twelve_of237` (`:290`) using
  `sqfInt_eq_self_of_natAbs_squarefree` and the 2-adic non-cube lemmas
  `not_isCube_six254` (`:266`), `not_isCube_ten254` (`:275`), via
  `padicValRat_two_six254` (`:235`) and `padicValRat_two_ten254` (`:246`).
- `git status --short` reports `?? ProofGen/Erdos479/Phase254MkInstances.lean`;
  hence at commit HEAD `d31fe89` the memo's "not yet a declaration" statement
  was true, and the file is not covered by the brief's quoted build/audit.
- The memo's own W2 evidence at `Phase76Capstone.lean:240`
  (`theorem d2arith_six_1_3 : d2arith 1 3 6 = 2`) is present as stated; no
  declaration `d2arith 1 3 10` was found by grep.

**One-line justification:** The numerical claim is now formalized in the
untracked `Phase254MkInstances.lean:366,384`, so the memo's "not a declaration"
status is stale on disk (and true only for tracked HEAD `d31fe89`).

---

## 3. Claim: the `t^ℓ` refutation (prime `ℓ ≥ 5`) is NOT in the tree

**Verdict: CORRECT.**

**Evidence**
- `ProofGen/Erdos479/Phase253OrbitDensityZero.lean:48–49` states explicitly:
  "The general-`ℓ` principal core of N2 is not attempted."
- The only tracked `OrbitKLogFive237` refutations found are:
  `not_orbitKLogFive237_sq`
  (`ProofGen/Erdos479/Phase252OrbitSquareCube.lean:572`),
  `not_orbitKLogFive237_cube`
  (`ProofGen/Erdos479/Phase252OrbitSquareCube.lean:590`),
  `not_orbitKLogFive237_neg_three_sq237`
  (`ProofGen/Erdos479/Phase253OrbitDensityZero.lean:272`),
  plus `not_orbitKLogFive237_sixth_pow237`
  (`Phase249OrbitCheap.lean:907`, composite exponent `6`),
  `not_orbitKLogFive237_four` (`Phase237RefuteFourB.lean:521`), and conditional
  four-power results (`Phase237RefuteFourPow.lean:547`,
  `Phase237OrbitRefutePow.lean:221,282`).
- A grep of `ProofGen/` for `not_orbitKLogFive237_ell_pow` and for
  `OrbitKLogFive237 (t^ℓ)`-shape prime-`ℓ≥5` declarations found no such
  theorem (the only `ell_pow` hits are unrelated Dedekind-bound lemmas in
  `Phase222Dedekind.lean:599` and `Phase223SmallTranche.lean:28`).
- The general-`ℓ` §3 core is only proposed in `WALL_KUMMER3.md` W3, not
  implemented in either `Phase253` or `Phase252`.

**One-line justification:** The explicit header disclaimer and grep of all
tracked Lean declarations agree that no general prime-`ℓ ≥ 5` `t^ℓ` refutation
exists in the tree.

---

## 4. Claim: the `Mk = ⊤` / KMN degree-formula route

**Verdict: CORRECT in substance** (with a minor caveat: two of the "absent"
hops are already almost packaged in the tree; see below).

**Evidence**
- The KMN formula exists:
  `ProofGen/Erdos479/Phase86LevelResiduals.lean:1522`:
  `theorem finrank_KMN_eq_arithComplete_final ... : Module.finrank ℚ (KMN m n k)
  = (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arithAll86 m n k`,
  with the stated `hr` hypothesis (`:1525–1526`).
- The `d2arithAll86` chain exists:
  `d2arithAll86_eq_d2arithAll` (`Phase86LevelResiduals.lean:1599`),
  `d2arithAll_eq_d2arith_of_factorization_two_le_two`
  (`Phase85TwoPartAll.lean:1231`), and `d2arith_six_1_3`
  (`Phase76Capstone.lean:240`). `d2arith 1 3 10` is not a declaration (grep).
- `Mk = ⊤` over `Fcyc`: `adjoin_betaMk_eq_top`
  (`Phase95SubfieldBridge.lean:171`) and the abbreviation `Mk` at
  `Phase95SubfieldBridge.lean:53–54` (`IntermediateField.adjoin (Fcyc 1 ℓ k)
  {betaK 1 ℓ k}`). This is a statement inside `Mk`/`KMN`, not an identification
  `[Mk ℓ k] = [KMN 1 ℓ k]`; no such finrank equality was found by grep.
  `adjoin_betaK_eq_top` is at `Phase58Split.lean:208`.
- KMN generators: `alphaC`/`alphaK` at `Phase53LocalFactor.lean:1048,1118`,
  `alphaC_pow` at `:1070`.
- **Caveat on "alphaK 1 3 k = 2 absent":** no lemma with that exact name exists,
  but it follows immediately from the existing declarations
  `twoC_eq_alphaC` (`Phase239K2MN.lean:79`) and `twoC_pow`
  (`Phase240K2MNSplit.lean:45`): with `m = 1`, `twoC 1 ^ 1 = 2` and
  `twoC 1 = alphaC 1`. Also `restrictScalarsAlgEquiv`
  (`Phase95SubfieldBridge.lean:386`) and `restrictScalars_mkField_eq`
  (`Phase95SubfieldBridge.lean:427`) already provide the restricted-field
  equality for the `Mk` field, reducing the port described as hop (ii).
  Consequently the "three hops absent" phrasing overstates the work, though the
  memo's bottom line—no packaged KMN-side `[Mk] = [KMN 1 3 ·]` finrank theorem
  in the tree, and W1 is the more direct route—is supported.

**One-line justification:** The cited KMN formula and `d2arithAll86` chain are
real and `adjoin_betaMk_eq_top` is only a generation statement over `Fcyc`, not
a finrank identification; the caveat is that `alphaK 1 3 = 2` is immediate from
existing `twoC` lemmas and `restrictScalars_mkField_eq` already exists.

---

## 5. Within-excess `ℓ = 3` claims

**Verdict: CORRECT** (all quoted `[PROVED]` bounds are present exactly; the
adversarial barrier remains `[NEW-LEAN]` as labelled, not a tree declaration).

**Evidence**
- Exact form: `ProofGen/Erdos479/Phase253OrbitDensityZero.lean:320`:
  `theorem withinExcessFour251_three237 (X : ℕ) (k : ℤ)` gives
  `withinExcessFour251 X 3 k = (1 / 2) * (cubeDiff225 X k) ^ 2 -
  (if Odd (orbitCountNatFour237 X 3 k 3) then (1 / 2 : ℝ) else 0)`.
- Remainder parity form: `withinRemainderFour_three237`
  (`Phase253OrbitDensityZero.lean:297`) is
  `withinRemainderFour237 X 3 k = if Odd (...) then (1/2) else 0`.
- Two-sided bounds: `ProofGen/Erdos479/Phase253OrbitDensityZero.lean:327`:
  `theorem withinExcessFour251_three_bounds237 (X : ℕ) (k : ℤ) :
  (1 / 2) * (cubeDiff225 X k) ^ 2 - 1 / 2 ≤ withinExcessFour251 X 3 k ∧
  withinExcessFour251 X 3 k ≤ (1 / 2) * (cubeDiff225 X k) ^ 2`.
- Necessary `D`-condition: `cubeDiff_sq_le_of_withinExcess251`
  (`Phase253OrbitDensityZero.lean:337`) gives `∃ C > 0, ∃ X₀, ∀ X ≥ X₀,
  (cubeDiff225 X k)^2 ≤ C * X * Real.sqrt X / (Real.log X)^5 + 1`, matching the
  memo's "necessary only" reading.
- Upstream anchors:
  `withinOrbitFour_three237` (`Phase237OrbitWithin.lean:352`) states
  `withinOrbitFour237 X 3 k = (1 / 2) * (cubeDiff225 X k) ^ 2`;
  `withinExcessFour251` (`Phase251WithinMin.lean:99`),
  `withinExcessFour251_nonneg` (`Phase251WithinMin.lean:120`),
  `withinFourLogFive237_iff_withinExcess251`
  (`Phase251WithinMin.lean:143`).
- W4 barrier: no declaration
  `eventually_withinOrbit237_advFourVal227_three237` was found (grep), while
  the χ² adversarial result `not_fourRepChiSqZ237_advFourVal227` exists at
  `Phase237ChoiceFree.lean:333`; `advFourVal227` is defined at
  `Phase227FourCubic.lean:647`. This is consistent with the memo marking its
  within-barrier as `[NEW-LEAN]` rather than `[PROVED]`.
- The "no master-scale upper bound" statement is an interpretive consequence
  of the proved upper bound `≤ D²/2` plus scale comparison, not a standalone
  Lean theorem; its formal ingredients (`withinExcessFour251_nonneg`,
  `cubeDiff_sq_le_of_withinExcess251`, and the quoted bounds) are present.

**One-line justification:** The exact `ℓ = 3` identity, two-sided `D²/2` bounds,
and necessary quadratic condition are all present verbatim at the cited lines,
and the adversarial within-barrier is appropriately not claimed as proved.

---

## Self-assessment

- **Could verify by reading/grep:** presence, exact names, line numbers, and
  theorem statements of every `[PROVED]` anchor cited in the five claims; the
  absence of a general prime-`ℓ ≥ 5` `t^ℓ` refutation; the absence of a
  packaged `[Mk 3 ·] = [KMN 1 3 ·]` finrank theorem; the untracked status of
  `Phase254MkInstances.lean` (via `git status --short`) and its full W1 proof
  text, including a visual scan showing no `sorry`/`admit`/custom axiom markers.
- **Could not verify:** compilation, axiom audit, or absence of elaboration
  issues for the untracked `Phase254MkInstances.lean` (no Lean/lake commands were
  permitted); the memo's quoted build/axiom counts were not re-run; the
  paper-level claims (difficulty ratings, W3/W5 proof plans, and the W4
  "no master-scale upper bound" interpretive conclusion) are not kernel-checked
  declarations and remain unverified beyond consistency with the cited lemmas.
