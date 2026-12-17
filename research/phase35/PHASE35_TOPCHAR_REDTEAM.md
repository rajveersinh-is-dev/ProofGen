# Phase 35 — S3 TopChar Formalization Red Team

**Role:** S3 (TopChar Formalization Red Team), Phase 35, Erdős Problem 479.
**Date:** 2026-12-09.
**Deliverable:** this report only. No Lean files were edited by S3.
**Audited snapshot:** `ProofGen/Erdos479/Phase35TopT1.lean` (173 lines, in-tree
at HEAD `2475e67` during this review), against `Phase34TopChar.lean` (167
lines), `Phase32TopBlock.lean`, `Phase26LSQ.lean`, `Phase15HDBridge.lean`.
**Method:** line-by-line audit of the lead's three-item plan against the
actual in-tree statements/proofs, plus scratch Lean checks in temp files
importing `ProofGen.Erdos479.Phase34TopChar` (commands/results in §6).

## Executive verdicts

| # | Item | Location in `Phase35TopT1.lean` | Verdict |
|---|------|----------------------------------|---------|
| 1 | Filter equality `(admLeFour k X).filter (¬ord ≤ X/4) = (admLeFour k X).filter (2·ord = p−1 ∧ X < 4·ord)` | lines 35–47 | **PASS.** Membership-relative (both conjuncts of `mem_admLeFour_iff` are load-bearing); `omega` handles both `Nat.div` steps. Lead's suggested lemma name `Nat.lt_div_iff_mul_lt` is the wrong form — see §1. Edge cases verified in Lean (§1.2). |
| 2 | `TopT1CharSumFour` over t₁-filter = `TopCharSumFour`; `UTCHyp1Four ⟺ UTCHypFour` | lines 50–54, 64–67, 82–98 | **PASS in actual form.** Summand copied verbatim; `open Classical` present (line 32). Only the `⟹` direction (`UTCHypFour_of_UTCHyp1Four`) is in-tree; the iff is **not** a named theorem in-tree — scratch-proved in §2.2, recommended addition. |
| 3 | CS bound `‖topMoving‖² ≤ card(filter)·Σ_{filter} pairs` | lines 110–129 (`norm_topMovingSumFour_sq_le`) | **PASS**, but the in-tree proof uses the **real** Chebyshev route (mirroring Phase 32's `smallMovingSumFour_sq_le`), not the lead plan's ℂ route via `norm_sum_sq_le_card_mul_sum_norm_sq`. The ℂ route is also correct — scratch-compiled in §3.2 — modulo one attribution correction: `cast_topMovingSumFour_eq` alone does not identify `∑ D_p` with `↑(topMoving)` (§3.3). |

None of items 1–3 discharges `UTCHyp1Four`/`TopBlockHypFour` analytically:
item 2 is a repackaging by filter equality, item 3 is a squared bound
carrying the usual `√N` loss. The file's own header (lines 19–25) states
both honestly.

---

## 1. Filter equality — PASS (membership-relative)

Actual statement/proof (lines 35–47):

```lean
theorem filter_top_eq_t1Four (k : ℤ) (X : ℕ) :
    (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4) =
      (admLeFour k X).filter (fun p => 2 * ordFour p = p - 1 ∧ X < 4 * ordFour p) := by
  apply Finset.filter_congr
  intro p hp
  have hpAdm := (mem_admLeFour_iff.mp hp).2
  have hpX : p ≤ X := (mem_admLeFour_iff.mp hp).1
  constructor
  · intro h
    have hgt : X / 4 < ordFour p := by omega
    exact ⟨ordFour_eq_half_of_gt hpAdm hpX hgt, by omega⟩
  · intro h
    omega
```

### 1.1 Proof audit

- `Finset.filter_congr` signature (`#check` in scratch):
  `(∀ x ∈ s, p x ↔ q x) → filter p s = filter q s`. The hypothesis is
  **per-member of `admLeFour k X`**, and both extracted facts are used:
  `hpX : p ≤ X` and `hpAdm : p ∈ admissibleFourPrimes k` (lines 40–41,
  two separate `mem_admLeFour_iff.mp hp` calls — harmless duplication).
  This is the correct and only sound route, because:
  - Forward needs `ordFour_eq_half_of_gt hpAdm hpX hgt` (Phase 34:38–40)
    for `2 * ordFour p = p − 1`; `hgt` is `not_le.mp h` in disguise,
    here discharged by `omega` from `h : ¬ ordFour p ≤ X / 4`.
  - Forward's second component `X < 4 * ordFour p` is `omega` from
    `hgt` (context carries it into the anonymous `by omega`).
  - Backward needs only `h.2 : X < 4 * ordFour p`; `omega` destructures
    the conjunction hypothesis and the division atom. ✓
- **Lemma-name correction to the lead sketch:** the suggested
  `Nat.lt_div_iff_mul_lt` is *not* the clean form. Scratch `#check`:
  ```
  @Nat.lt_div_iff_mul_lt : 0 < k → (x < y / k ↔ x * k < y - (k - 1))
  @Nat.div_lt_iff_lt_mul : 0 < k → (x / k < y ↔ x < y * k)
  ```
  The first has the awkward `y - (k - 1)` floor correction; the second
  is exact for `X / 4 < d ↔ X < d * 4`. Either way `omega` (actual
  proof) closes both div steps directly — scratch-verified isolated:
  `example (h : X / 4 < d) : X < 4 * d := by omega` and converse,
  exit 0. Recommend keeping `omega`; do not transcribe
  `Nat.lt_div_iff_mul_lt`.

### 1.2 ⚠ Membership-relative: the predicate iff is false unconditionally

The iff between the two filter predicates does **not** hold for abstract
`(p, X, d)` — the first conjunct `2d = p − 1` is arithmetic unrelated to
`X, d` absent `ordFour_eq_half_of_gt`. Scratch-compiled countermodel
(`decide` on literals):

```lean
example : ¬ ((¬ (10 : ℕ) ≤ 30 / 4) ↔ (2 * (10 : ℕ) = 100 - 1 ∧ 30 < 4 * (10 : ℕ))) := by
  decide
```

So `filter_top_eq_t1Four` must never be restated as an unconditional
predicate equivalence, nor applied to a filter over a set larger than
`admLeFour k X` (e.g. `Finset.Icc 0 X`) without re-adding admissibility.
Inside `Finset.filter_congr` with `hp : p ∈ admLeFour k X`, the proof is
complete. (Contrast the base-2 filter in the same file, lines 57–80:
`¬d ≤ X/4 ↔ X < 4d` *is* unconditional, hence its `ext` + `omega`
proof needs no membership extraction.)

### 1.3 Edge cases (lead's examples, Lean-verified)

Ord values proved in scratch (kernel `decide` on `ZMod` equalities, no
`native_decide`):

```lean
example : ordFour 3 = 1 := by
  unfold ordFour
  have h : (4 : ZMod 3) = 1 := by decide
  rw [h]; simp
example : ordFour 5 = 2 := by
  unfold ordFour
  exact orderOf_eq_prime (p := 2) (by decide) (by decide)
```

| p | X | ord | X/4 | LHS `¬ord ≤ X/4` | RHS `2ord=p−1 ∧ X<4ord` |
|---|---|-----|-----|------------------|--------------------------|
| 3 | 4 | 1 | 1 | false (`¬1≤1`) | false (`4<4` fails) ✓ |
| 5 | 8 | 2 | 2 | false (`¬2≤2`) | false (`8<8` fails) ✓ |
| 5 | 7 | 2 | 1 | true | true (`7<8`) ✓ boundary neighbour |
| 3 | 3 | 1 | 0 | true | true (`3<4`) ✓ |

The first two rows are the lead's cases (both predicates false at the
exact boundary `X = 4·ord`); rows 3–4 pin the last-true side
`X = 4·ord − 1`. Independent Python sweep (odd primes `p ≤ X ≤ 200`,
actual `ord_p(4)` computed by iteration): **4820 cases, 0 mismatches**
(sanity check only; the Lean proof above is the verification).

**Naming verdict:** keep the in-tree name `filter_top_eq_t1Four` and the
orientation `¬≤`-filter (Phase 34's) `=` t₁-filter (new). This orientation
lets `TopCharSumFour_eq_TopT1` rewrite forward (§2).

---

## 2. `TopT1CharSumFour`, `UTCHyp1Four` — PASS; iff missing in-tree

### 2.1 Definitions and identity (lines 50–67, 82–85)

`TopT1CharSumFour` (lines 50–54) differs from Phase 34's `TopCharSumFour`
(lines 84–88) **only in the filter predicate**; the summand is copied
character-for-character:

```lean
(Nat.totient (ordFour p) : ℂ)⁻¹ *
  ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
    χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ
```

Conditions, both satisfied in-tree: `open Classical` at line 32 (required
for the `Finset.univ.erase` `DecidableEq (DirichletCharacter …)`
instance; an importing file does not inherit Phase 34's `open`), and the
filter is over `admLeFour k X` so §1 applies. Identity proof (lines
64–67) is minimal:

```lean
theorem TopCharSumFour_eq_TopT1 (k : ℤ) (X : ℕ) :
    TopCharSumFour k X = TopT1CharSumFour k X := by
  unfold TopCharSumFour TopT1CharSumFour
  rw [filter_top_eq_t1Four]
```

Orientation note: the in-tree eq is `TopChar = TopT1` (rewrite the
`¬≤` filter forward). A scratch variant with the reverse orientation
(`rw [← filter_eq]`) also compiles — but pick one and keep all
downstream `rw`s consistent with it.

`UTCHyp1Four` (lines 83–85) is `UTCHypFour` (Phase 34:116–118) with
`TopT1CharSumFour` substituted; the `mainFour` cast lambda is identical.
**Naming verdict:** keep in-tree `UTCHyp1Four` (lead shorthand `UTCHyp1`
+ base suffix, matching `UTCHypFour/Two`); do not rename.

### 2.2 Transfer: only `⟹` in-tree; iff scratch-proved

In-tree (lines 93–98): `UTCHypFour_of_UTCHyp1Four` via
`hfun : TopCharSumFour k = TopT1CharSumFour k := funext (TopCharSumFour_eq_TopT1 k)`,
then `unfold … at *; rwa [hfun]`. Correct. But there is **no iff theorem**
in-tree, while the file header/commentary and downstream text
("UTCHyp1 ≡ UTCHyp") read as an equivalence. The missing direction is
free — scratch-compiled under the actual names (exit 0, no output);
recommended addition if the iff is cited:

```lean
theorem UTCHyp1Four_iff_UTCHypFour {k : ℤ} :
    UTCHyp1Four k ↔ UTCHypFour k := by
  have hfun : TopCharSumFour k = TopT1CharSumFour k :=
    funext (TopCharSumFour_eq_TopT1 k)
  unfold UTCHyp1Four UTCHypFour
  rw [← hfun]
```

Mechanics worth recording for the implementer: the rewrite needs the
**function** equality `TopT1CharSumFour k = TopCharSumFour k` obtained by
`funext`, because `UTCHyp*` unfolds to `IsLittleO atTop (TopT1CharSumFour k) …`
with the head function unapplied — a pointwise `simp only [TopCharSumFour_eq_TopT1]`
does not fire there. `congr`-style proofs must first reduce to that
funext equality. Non-blocking: restrict citations to `⟹` until the iff
is added.

---

## 3. CS bound over the top filter — PASS (two routes; one attribution fix)

### 3.1 Actual in-tree route (real Chebyshev), lines 110–129

Statement (`norm_topMovingSumFour_sq_le`): `‖topMovingSumFour k X‖² ≤
(card of ¬≤-filter : ℝ) · ∑_{p ∈ ¬≤-filter} (pairsCardFour k p : ℝ)`
(inline pairs sum; no `PairsSumTopFour` def in-tree). Proof mirrors
Phase 32's `smallMovingSumFour_sq_le` (lines 82–99) exactly: unfold
`topMovingSumFour`, real `sq_sum_le_card_mul_sum_sq` over
`f p := (nuFour k p : ℝ) − mainTermFour k p`, `Real.norm_eq_abs`/`sq_abs`,
per-term `defectSqFour_term_le` with `Complex.norm_real` cast conversion,
closing `calc` via `sq_abs`. Admissibility per term:
`(Finset.mem_filter.mp hp).1` → `mem_admLeFour_iff.mp … |>.2` (line 124)
— the exact extraction the lead plan prescribes. ✓ Compiles clean
(actual file, §6).

### 3.2 Lead-plan ℂ route — also correct (scratch-compiled)

The sketched route via Phase 26's generic ℂ lemma
`norm_sum_sq_le_card_mul_sum_norm_sq (s) (D) :
‖∑ i ∈ s, D i‖² ≤ (s.card : ℝ) · ∑ i ∈ s, ‖D i‖²` also works. Scratch
(compiled, provisional names; `PairsSumTopFour` is the scratch-only def
over the `¬≤` filter, parallel to `PairsSumSmallFour`):

```lean
theorem topMovingSumFour_sq_le (k : ℤ) (X : ℕ) :
    ‖topMovingSumFour k X‖ ^ 2 ≤
      (((admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4)).card : ℝ) *
        PairsSumTopFour k X := by
  have hsum : (((topMovingSumFour k X : ℝ)) : ℂ) =
      ∑ p ∈ (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4),
        (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ) := by
    unfold topMovingSumFour
    rw [Complex.ofReal_sum]
  have hCS := norm_sum_sq_le_card_mul_sum_norm_sq
    ((admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4))
    (fun p => (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ))
  rw [← hsum, Complex.norm_real] at hCS
  refine le_trans hCS ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold PairsSumTopFour
  exact sum_norm_sq_cast_sub_le_pairs_of_subset (Finset.filter_subset _ _)
```

Load-bearing details, each scratch-verified:

- **`D_p` cast nesting must match `defectSqFour_term_le` syntactically:**
  `#check` gives `‖↑(↑(nuFour k p) − mainTermFour k p)‖² ≤ ↑(pairsCardFour k p)`,
  i.e. `(((nuFour k p : ℝ) − mainTermFour k p : ℝ) : ℂ)`. Writing
  `(nuFour k p : ℂ) − (mainTermFour k p : ℂ)` instead breaks the
  `exact`/`sum_le_sum` step without an intervening `push_cast`.
- **Summed defect bound over arbitrary sub-filters** — both forms
  compiled; the subset form is the stronger/cleaner statement:
  ```lean
  theorem sum_norm_sq_cast_sub_le_pairs_of_subset {k : ℤ} {X : ℕ}
      {s : Finset ℕ} (hs : s ⊆ admLeFour k X) :
      (∑ p ∈ s, ‖(((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ)‖ ^ 2) ≤
        ∑ p ∈ s, (pairsCardFour k p : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    exact defectSqFour_term_le (mem_admLeFour_iff.mp (hs hp)).2
  ```
  The literal filter form (`[DecidablePred pred]`, adm via
  `(Finset.mem_filter.mp hp).1` then `mem_admLeFour_iff.mp … |>.2`) also
  compiled. ⚠ For a bare `s` with **no** `s ⊆ admLeFour k X` hypothesis
  the summed bound is unprovable — `defectSqFour_term_le` requires
  admissibility per term; the subset/filter hypothesis is not optional.
- **Norm conversion:** after `rw [← hsum]`, `hCS` is about
  `‖↑(topMovingSumFour k X)‖` (ℂ norm); `Complex.norm_real`
  (`‖↑r‖ = ‖r‖`, `#check`-verified) rewrites it to the real norm in the
  goal statement. Skipping it leaves a type-correct but syntactically
  mismatched `exact`.
- **t₁-indexed corollary** (if downstream wants card/pairs over the t₁
  filter): scratch-compiled by `rw [← filter_top_eq_t1Four]` transporting
  **both** factors together — swapping only the pairs sum or only the
  card would be a silent mismatch against the `¬≤`-indexed primary form.

### 3.3 ⚠ Attribution correction: `cast_topMovingSumFour_eq` ≠ `∑ D_p = ↑top`

The lead sketch says to use `cast_topMovingSumFour_eq` (Phase 34:98–99)
"to identify `∑ D_p = ↑(topMoving)`". As stated that theorem equates
`↑(topMovingSumFour k X)` with `TopCharSumFour k X` — it never mentions
`∑ D_p`. Two correct bridges, both scratch-compiled:

1. **Direct (recommended, shorter):** `hsum` above — unfold
   `topMovingSumFour` (Phase 32:42–44, already a sum of per-prime real
   differences) + `Complex.ofReal_sum`. No orthogonality needed, no
   `Finset.sum_sub_distrib` (that was for `nuSum − main` difference-of-sums).
2. **Via Phase 34:** `rw [cast_topMovingSumFour_eq]`, unfold
   `TopCharSumFour`, `Finset.sum_congr rfl`, per term
   `nuFour_sub_mainTermFour_eq …` — note the per-term goal is
   `↑(ν−main) = totient⁻¹·∑χ …`, i.e. the lemma **itself, not `.symm`**
   (scratch first attempt with `.symm` reproduced the type mismatch and
   was corrected; final form exits 0).

Recommendation: **keep the in-tree real route and name**
(`norm_topMovingSumFour_sq_le`, inline pairs sum). It is parallel to
`smallMovingSumFour_sq_le`, needs no new `PairsSumTopFour` def, and
avoids the cast-identification step entirely. Do not add the ℂ-route
theorem as a duplicate without a docstring distinguishing the routes.

### 3.4 Analytic caveat (non-blocking)

The CS bound is squared with the `√N` loss the header flags
(overshoot `≍ X/(log X)^{3/2}`); it does not imply
`IsLittleO`-smallness of the top sum. Converting it to an `o(Main)`
statement would require an additional bound hypothesis plus the sqrt
transfer pattern of Phase 32's `smallMovingSumFour_isLittleO_of_bound`
(lines 137–166). Item 3 as scoped (the bound itself) is correct.

---

## 4. Exact recommended statements (consolidated)

Keep all in-tree names/statements; add only the iff:

```lean
-- KEEP (in-tree, lines 35–37): filter_top_eq_t1Four
theorem filter_top_eq_t1Four (k : ℤ) (X : ℕ) :
    (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4) =
      (admLeFour k X).filter (fun p => 2 * ordFour p = p - 1 ∧ X < 4 * ordFour p)

-- KEEP (in-tree, lines 50–54): TopT1CharSumFour (summand = Phase 34's, verbatim;
-- t₁ filter above; requires `open Classical` in scope)

-- KEEP (in-tree, lines 64–67): TopCharSumFour_eq_TopT1 (orientation TopChar = TopT1)

-- KEEP (in-tree, lines 83–85): UTCHyp1Four
def UTCHyp1Four (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (TopT1CharSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

-- KEEP (in-tree, lines 93–98): UTCHypFour_of_UTCHyp1Four
-- ADD (scratch-proved §2.2): UTCHyp1Four_iff_UTCHypFour

-- KEEP (in-tree, lines 110–114): norm_topMovingSumFour_sq_le
--   ‖topMovingSumFour k X‖ ^ 2 ≤ (card ¬≤-filter : ℝ) *
--     ∑ p ∈ ¬≤-filter, (pairsCardFour k p : ℝ)
```

Optional, only if a downstream ℂ-route consumer appears (scratch names,
§3.2): `PairsSumTopFour` + `topMovingSumFour_sq_le` + t₁ corollary
`topMovingSumFour_sq_le_t1Filter`.

## 5. Residual risks (non-blocking)

1. **Iff not in-tree** (§2.2): until `UTCHyp1Four_iff_UTCHypFour` is
   added, cite only `UTCHypFour_of_UTCHyp1Four`; the reverse direction
   is scratch-proved and one rewrite away.
2. **Membership-relative filter eq** (§1.2): never detach the predicate
   iff from `p ∈ admLeFour k X`; the countermodel is compiled.
3. **`open Classical`** must precede any new file defining a
   `TopT1CharSum*` (erase instance). Present in `Phase35TopT1.lean:32`. ✓
4. **Cast nesting / norm conversion** (§3.2–3.3) if the ℂ route is ever
   transcribed: exact `D_p` form, `← hsum` direction, `Complex.norm_real`.
5. **No analytic discharge:** items 1–3 are formal reshaping + CS bound;
   `UTCHyp1Four` remains exactly as open as `UTCHypFour`.
6. **Build gate:** S3 did not run `lake build` (no Lean edits by S3) and
   made no edits to `Phase35TopT1.lean`. S3 evidence is single-file
   elaboration of the actual file and scratch files against prebuilt
   Phase 34 oleans (§6). The lead's Phase 35 verification report records
   a full `lake build` exit 0 (8348 jobs) on the pre-commit snapshot;
   after any iff addition, re-run `lake build` before sign-off.

## 6. Verification evidence (exact commands, exit codes, warnings)

All Lean runs: toolchain `v4.36.0` (`lean-toolchain`), from repo root,
scratch files under `%TEMP%\opencode\phase35s3\` importing
`ProofGen.Erdos479.Phase34TopChar` unless stated.

| Check | Command | Result |
|-------|---------|--------|
| Name/signature probes (`Finset.filter_congr`, `ordFour_eq_half_of_gt`, `norm_sum_sq_le_card_mul_sum_norm_sq`, `defectSqFour_term_le`, `cast_topMovingSumFour_eq`, `Nat.lt_div_iff_mul_lt` vs `Nat.div_lt_iff_lt_mul`, isolated `omega` div examples) | `lake env lean …\phase35s3\Probe.lean` | exit 0; signatures as quoted in §§1–3 |
| Provisional-name integrated scratch: filter eq, `TopT1CharSumFour`, eq, `UTCHypT1Four ⟺`, subset+filter summed defect bounds, ℂ-route CS + t₁ corollary, alternative cast identification | `lake env lean …\phase35s3\ScratchP35.lean` | **exit 0, no output** (final version; earlier iterations: unused-variable lint on term-mode `sum_le_sum` lemma — fixed by tactic proof; `.symm` mismatch in alternative identification — fixed per §3.3) |
| Actual-names scratch (base 4 as in-tree + missing iff `UTCHyp1Four_iff_UTCHypFour`) | `lake env lean …\phase35s3\ScratchActualNames.lean` | **exit 0, no output** |
| Edge cases (`ordFour 3 = 1`, `ordFour 5 = 2`, boundary `decide`s, abstract countermodel, `#check Nat.div_lt_iff_lt_mul / Nat.lt_div_iff_mul_lt / Complex.norm_real`) | `lake env lean …\phase35s3\ScratchEdge.lean` | exit 0; `#check` outputs as quoted |
| Axiom audits of scratch theorems (7 + 4 declarations) | `lake env lean …\phase35s3\ScratchP35Axioms.lean`, `…\ScratchActualNamesAxioms.lean` | exit 0; each: `[propext, choice, Quot.sound]` |
| **Actual in-tree file** | `lake env lean ProofGen\Erdos479\Phase35TopT1.lean` | **exit 0, no output (no errors/warnings)** |
| Axiom audit on a copy of the actual file (`filter_top_eq_t1Four`, `TopCharSumFour_eq_TopT1`, `UTCHypFour_of_UTCHyp1Four`, `norm_topMovingSumFour_sq_le`) | `lake env lean …\phase35s3\ActualPhase35Axioms.lean` | exit 0; each `[propext, choice, Quot.sound]` |
| Phase 34 dependency single-file check | `lake env lean ProofGen\Erdos479\Phase34TopChar.lean` | exit 0; one pre-existing line-75 `haveI` linter warning (base-2 lemma, out of scope) |
| Numeric sweep (odd primes `p ≤ X ≤ 200`, actual `ord_p(4)`) | `python …\phase35s3\brute.py` | `checked 4820 … mismatches: 0` + edge table §1.3 |

**Scope of evidence:** single-file `lake env lean` elaborates the actual
`Phase35TopT1.lean` and its Phase 34 dependency against prebuilt oleans;
scratch results are exactly the snippets quoted. This is not a full
`lake build` by S3 (cf. §5.6), and no `sorry`/`admit`/custom axioms
appear in any checked snippet.

## 7. Bottom line

All three lead-plan items are **sound as implemented** in
`Phase35TopT1.lean`, with two corrections to the plan's letter: the
div-lemma name is `Nat.div_lt_iff_lt_mul` (or just `omega`, as done),
not `Nat.lt_div_iff_mul_lt`; and `cast_topMovingSumFour_eq` does not by
itself identify `∑ D_p` with `↑(topMoving)` — the ℂ route needs the
direct `Complex.ofReal_sum` bridge (scratch-compiled), while the in-tree
real-Chebyshev route sidesteps the issue and is recommended to keep.
The substantive cautions are downstream: the filter equality is
membership-relative (compiled countermodel to the unconditional iff),
the UTCHyp iff is not yet an in-tree theorem (scratch-proved, §2.2),
and formally `UTCHyp1Four ≡ UTCHypFour` with a `√N`-loss CS bound —
exact reshaping, no analytic progress.
