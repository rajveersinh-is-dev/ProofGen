# Phase 34 — S2 Top-Block Identity Red Team

**Role:** S2 (Top-Block Identity Red Team), Phase 34, Erdős Problem 479.
**Date:** 2026-12-09.
**Deliverable:** this report only. No Lean files were edited by S2.
**Audited snapshot:** `ProofGen/Erdos479/Phase34TopChar.lean` (167 lines, as found
in-tree during this review), against `Phase32TopBlock.lean`,
`Phase24AvgChar.lean`, `Phase15HDBridge.lean`, `Phase12SupplyEquivalence.lean`.
**Method:** line-by-line audit of the lead's three-item plan against the actual
in-tree statements/proofs, plus scratch Lean checks in temp files importing
`ProofGen.Erdos479.Phase32TopBlock` (and copies of the actual Phase 34 file
with probe theorems appended). Commands and exact results are in §5.

## Executive verdicts

| # | Item | Location in `Phase34TopChar.lean` | Verdict |
|---|------|-----------------------------------|---------|
| 1 | `ordFour_eq_half_of_gt`: admissible `p ≤ X`, `X/4 < ordFour p` ⟹ `2 * ordFour p = p - 1` | lines 38–64 | **PASS.** Statement true as stated, no hidden large-`X` assumption; proof compiles. Inclusion only — see warning below. |
| 2 | `TopCharSumFour` def + `cast_topMovingSumFour_eq` | lines 84–88, 98–104 | **PASS** in actual form. Two conditions (satisfied in-tree): `open Classical` in scope (line 34) for `Finset.univ.erase`; filter predicate identical to Phase 32's. |
| 3 | `UTCHypFour` def + `TopBlockHypFour_of_UTCHypFour` | lines 116–118, 126–134 | **PASS** as a formal transfer. Names `Asymptotics.isLittleO_iff`, `Complex.norm_real` verified. No sqrt/nonnegativity needed. Caveat: this is a repackaging, not analytic progress (§3). |

None of items 1–3 discharges `TopBlockHypFour`/`UTCHypFour` analytically.
Item 3 only rewrites the hypothesis in character form.

---

## 1. `ord_eq_half` — PASS, with an inclusion-only warning

Actual statement (lines 38–40), split-hypothesis form:

```lean
theorem ordFour_eq_half_of_gt {k : ℤ} {p X : ℕ} (hp : p ∈ admissibleFourPrimes k)
    (hpX : p ≤ X) (h : X / 4 < ordFour p) :
    2 * ordFour p = p - 1
```

### 1.1 Proof audit (lines 41–64)

- `hordpos` is taken **before** `obtain ⟨hprime, hpgt, -, -⟩ := hp` (line 42).
  This ordering matters: `obtain` consumes `hp`, so
  `ordFour_pos_of_mem_admFour hp` after line 42 fails with
  `Unknown identifier hpAdm/hp` — reproduced in scratch, fixed by the
  `have hpos` before destructuring. Actual file does it correctly.
- `hdvd : ordFour p ∣ (p - 1) / 2` (lines 43–44) is
  `orderOf_four_dvd_half hprime (by omega)` (Phase 12, lines 42–43:
  `∀ {p}, p.Prime → p ≠ 2 → orderOf 4 ∣ (p - 1) / 2`). Two checks:
  - `p ≠ 2` comes from admissibility's `2 < p` (`hpgt`), via `omega`. ✓
  - `ordFour p` is definitionally `orderOf (4 : ZMod p)` (Phase 15 line 48),
    so the term elaborates with **no unfold needed** — scratch-verified
    (`exact orderOf_four_dvd_half hprime hne2` against an `ordFour p ∣ …`
    goal). Fragility note only: this relies on delta-unfolding `ordFour`;
    a future refactor making `ordFour` irreducible would break line 43.
- Write `(p - 1) / 2 = ordFour p * t` (`obtain ⟨t, ht⟩`, line 45).
- `t ≥ 1` (lines 46–51): `by_contra` + `push Not at ht0` (modern syntax;
  the older `push_neg` is deprecated in this toolchain — scratch emitted
  deprecation warnings for it) + `interval_cases t` (forces `t = 0`) +
  `simp at ht` + `omega` against `hpgt : 2 < p`. ✓
  (Scratch variant: `rcases Nat.eq_zero_or_pos t` + `rw [h0, mul_zero] at ht`
  also compiles. Either way, `t = 0` must be excluded by rewriting the
  product — `omega` alone cannot, since it treats `ordFour p * t` as a
  nonlinear atom unrelated to `t`.)
- `t < 2` (lines 52–58): the load-bearing step. `have h2 : 2 * ordFour p ≤
  ordFour p * t` by `calc` + `Nat.mul_le_mul_left _ ht2` supplies exactly the
  nonlinear link `omega` needs; then `omega` closes from
  `ht : (p-1)/2 = ordFour p * t`, `h : X/4 < ordFour p`, `hpX : p ≤ X`,
  treating the three `Nat.div`-by-constant terms linearly. ✓
  Readability nit (non-blocking): the actual proof never names
  `p / 4 ≤ X / 4` (`Nat.div_le_div_right hpX`, signature
  `∀ {a b c : ℕ}, a ≤ b → a / c ≤ b / c` — scratch-`#check`ed; my scratch
  proof carried it explicitly as `hple`). The in-tree proof relies on
  `omega`'s preprocessing of `hpX` + division atoms. It compiles, but an
  explicit `hple` line would make the arithmetic auditable without
  unfolding `omega`'s normalisation.
- `t = 1`, final step (lines 59–64): `subst`, oddness from
  `hprime.odd_of_ne_two`, `simp at ht`, `omega` with `p = 2s+1`. Oddness is
  genuinely needed here: `(p-1)/2 = ordFour p` implies `2 * ordFour p = p-1`
  only for odd `p`. ✓

**No hidden assumptions:** only `2 < p` (admissibility), `p ≤ X`, and
`X/4 < ordFour p`. In particular there is no "`X` large" hypothesis, and
small cases are covered (e.g. `X < 4` forces `p = 3`, `ordFour 3 = 1`).
The lead's real-arithmetic sketch (`ord > X/4 ≥ p/4`, `t ≥ 2 ⇒
t·ord ≥ 2·ord > p/2 > (p-1)/2`) is exactly what the compiled proof does,
with `Nat.div` floors handled by `omega` after the `h2` link is supplied.

### 1.2 ⚠ Inclusion, not equality (downstream trap)

The lemma gives only one inclusion:

```
{p ∈ admLeFour k X | X/4 < ordFour p} ⊆ {p ∈ admLeFour k X | 2 * ordFour p = p - 1}
```

The conclusion does not recover `X/4 < ordFour p` (half-order primes with
`p ≪ X` satisfy `ordFour p = (p-1)/2 ≤ X/4` and are **not** in the top
block). Any downstream step that replaces the top filter by
"`2 * ordFour p = p - 1`" without retaining the `X/4 <` (equivalently
`p` comparable to `X`) condition is **false**. The lemma must be applied
member-wise to the existing filter, as in this scratch bridge (compiled
on a copy of the actual file; the same pattern with the `admLeFour`-form
statement was compiled in `ScratchFinal.lean`):

```lean
theorem bridge_probe_ordFour_eq_half_of_mem_topFilter {k : ℤ} {X p : ℕ}
    (hp : p ∈ (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4)) :
    2 * ordFour p = p - 1 := by
  obtain ⟨hpLe, hnot⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpX, hpAdm⟩ := mem_admLeFour_iff.mp hpLe
  exact ordFour_eq_half_of_gt hpAdm hpX (not_le.mp hnot)
```

Note the third conversion: Phase 32's filter predicate is
`¬ ordFour p ≤ X / 4`, while the lemma wants `X / 4 < ordFour p`;
`not_le.mp` bridges them. Also compiled: the `p ∈ admLeFour k X` form of
the lemma statement (same proof body after the first `obtain`) and the
split form `ScratchSplit.lean` (exit 0, no warnings).

---

## 2. `TopCharSumFour` + cast identity — PASS in actual form

Actual definition (lines 84–88) uses Phase 32's exact filter predicate
`fun p => ¬ ordFour p ≤ X / 4`, **not** the lead plan's
`fun p => X / 4 < ordFour p`. This is the better choice: the cast identity
then needs no filter conversion. The integrand is copied verbatim from
`AvgCharSumFour` (Phase 24, lines 283–286): `(Nat.totient (ordFour p) : ℂ)⁻¹ *
∑ χ ∈ Finset.univ.erase 1, χ (↑(discLogFour k p))⁻¹ * charSumFour k p χ`
(source form: `χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ`).
Copying that integrand character-for-character is the safe implementation
route; the `χ` argument's inverse is in `ZMod (ordFour p)`, and any
re-parenthesisation changes the type.

Actual identity proof (lines 98–104) is minimal and compiles:

```lean
theorem cast_topMovingSumFour_eq (k : ℤ) (X : ℕ) :
    (((topMovingSumFour k X : ℝ)) : ℂ) = TopCharSumFour k X := by
  unfold topMovingSumFour TopCharSumFour
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact nuFour_sub_mainTermFour_eq (mem_admLeFour_iff.mp (Finset.mem_filter.mp hp).1).2
```

### 2.1 Deviations from the lead's sketched route (both verified)

- **`sum_sub_distrib` is unnecessary.** Phase 24's
  `cast_nuSumFour_sub_mainFour_eq` (lines 305–314) needs it because
  `nuSumFour − mainFour` is a difference of two sums. Here
  `topMovingSumFour` is *already* a sum of per-prime differences
  (Phase 32, lines 42–44), so `Complex.ofReal_sum` + `sum_congr` suffices.
- **Literal `push_cast at h` copy fails.** In scratch, after
  `have h := nuFour_sub_mainTermFour_eq hpAdm; push_cast at h`, `exact h`
  gave a type mismatch:
  `h : ↑(nuFour k p) − ↑(mainTermFour k p) = …` vs goal
  `↑(↑(nuFour k p) − mainTermFour k p) = …`.
  Phase 24's goal had the cast already split by its earlier
  `ofReal_sub`/`sum_sub_distrib` rewrites; here the goal term is a cast of
  a real subtraction, which is *syntactically* the LHS of
  `nuFour_sub_mainTermFour_eq` — hence plain `exact` (actual file) works.
  Either drop `push_cast`, or push_cast at the goal too / rewrite
  `Complex.ofReal_sub` per term.
- **Membership extraction** `(Finset.mem_filter.mp hp).1` then
  `(mem_admLeFour_iff.mp …).2` is the correct route to
  `p ∈ admissibleFourPrimes k` for `nuFour_sub_mainTermFour_eq`
  (Phase 24, lines 35–39). ✓

### 2.2 Conditions and the `<`-filter variant

- **`open Classical` is required** (actual file line 34). Without it,
  scratch failed at the `erase` with
  `failed to synthesize DecidableEq (DirichletCharacter ℂ (ordFour p))`
  (error recovery then emits misleading `declaration uses sorry` warnings).
  Phase 34's file has it before the def. ✓
- If the definition is ever rewritten with the lead's
  `filter (fun p => X / 4 < ordFour p)`, the identity needs one extra step,
  scratch-compiled (`Scratch3TopChar.lean`/`Scratch4UTC.lean`, exit 0):

  ```lean
  have hfilter : (admLeFour k X).filter (fun p => X / 4 < ordFour p) =
      (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4) :=
    Finset.filter_congr (fun p _ => not_le.symm)
  rw [hfilter, Complex.ofReal_sum]
  ```

  Both presentations were also scratch-proved equal as functions
  (`topChar_AB` in `Scratch3TopChar.lean`). Current in-tree choice avoids
  this entirely.

---

## 3. `UTCHypFour` transfer — PASS as formal rewriting; no analytic content

Actual definition (lines 116–118) and transfer (lines 126–134):

```lean
def UTCHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (TopCharSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

theorem TopBlockHypFour_of_UTCHypFour {k : ℤ} (h : UTCHypFour k) :
    TopBlockHypFour k := by
  unfold UTCHypFour at h
  unfold TopBlockHypFour
  rw [Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with X hX
  rw [← cast_topMovingSumFour_eq, Complex.norm_real, Complex.norm_real] at hX
  exact hX
```

- **Names verified** by `#check` in scratch:
  `Asymptotics.isLittleO_iff : f =o[l] g ↔ ∀ ⦃c : ℝ⦄, 0 < c →
  ∀ᶠ x in l, ‖f x‖ ≤ c * ‖g x‖` and
  `Complex.norm_real : ∀ (r : ℝ), ‖↑r‖ = ‖r‖`. ✓
- **No sqrt transfer needed.** Phase 32's `smallMovingSumFour_isLittleO_of_bound`
  (lines 137–166) goes through `Real.sqrt_le_left` etc. because its
  hypothesis bounds a *squared* quantity. Here both sides are norms of the
  same real quantities transported by the cast identity, so
  `Complex.norm_real` twice (once for the sum, once for `mainFour`) closes
  it directly; `mainFour_nonneg` is not needed. Copying the Phase 32
  sqrt skeleton here would be a detour. ✓
- **Reverse direction:** not stated in-tree, but scratch-compiled on a copy
  of the actual definitions (`ActualBridge.lean`, exit 0) by the symmetric
  two rewrites on the goal. So `UTCHypFour ↔ TopBlockHypFour` does hold
  given `cast_topMovingSumFour_eq`, and the file's "formally equivalent"
  comment (line 20) is defensible — but as an iff *theorem* it is not in
  the file. Non-blocking: add the reverse/iff if the comment is to be
  load-bearing.
- ⚠ **"Uniform" is a label, not extra strength.** `UTCHypFour` as defined
  is exactly `TopCharSumFour = o(Main)` for the aggregate top sum — no
  quantifier over dyadic blocks `j`, characters `χ`, or primes beyond
  what the sum already contains (contrast Phase 31's `UniDyadicHypFour`,
  lines 218–221, which has an explicit `∀ j` uniform rate). Downstream
  text must not read `UTCHypFour` as a uniform-over-`j` estimate.
- The file's own honest-status comment (lines 23–27: blocked by
  singleton fibres, Phase 29/32; exact sub-statement, not a viable route)
  is consistent with this audit. Item 3 changes the *form* of the open
  hypothesis; it does not weaken it.

---

## 4. Residual risks / recommendations (non-blocking)

1. **Inclusion-only lemma (§1.2):** keep the top filter explicit wherever
   `ordFour_eq_half_of_gt` is applied; consider adding the scratch bridge
   lemma (`…_of_mem_topFilter`) in-tree to centralise the
   `mem_filter` + `mem_admLeFour_iff` + `not_le.mp` conversions.
2. **Explicit `p/4 ≤ X/4`:** optional one-line readability hardening of
   `ordFour_eq_half_of_gt` (`Nat.div_le_div_right hpX`), so the `t < 2`
   step does not rely solely on `omega`'s div preprocessing.
3. **`UTCHypFour_iff_TopBlockHypFour`:** add the reverse direction in-tree
   (scratch-proved) if the equivalence is cited downstream.
4. **Base-2 analogues** (`TopCharSumTwo`, `TopBlockHypTwo_of_UTCHypTwo`,
   lines 90–145) follow the identical patterns and were not separately
   audited beyond compilation; the one warning in the file is there —
   see §5.
5. **Full build gate:** S2 did *not* run `lake build` (no Lean edits by
   S2; `Phase34TopChar.lean` is imported by `ProofGen.lean:95` and
   `Main.lean:66`, so the lead's full build covers it). The lead should
   confirm a clean full `lake build` after final integration; S2's
   evidence is single-file elaboration against the already-built
   Phase 32 oleans plus the scratch files below.

## 5. Verification evidence (exact commands, exit codes, warnings)

All runs: Lean `v4.36.0` (`lean-toolchain`), from the repo root, scratch
files under `%TEMP%\opencode\phase34s2\` unless stated.

| Check | Command | Result |
|-------|---------|--------|
| Names/defeq probes (`orderOf_four_dvd_half` defeq to `ordFour ∣ …`, `#check Asymptotics.isLittleO_iff`, `#check Complex.norm_real`, `nuFour_sub_mainTermFour_eq`, `cast_nuSumFour_sub_mainFour_eq`, `Nat.div_le_div_right`) | `lake env lean Scratch1.lean` | exit 0; `#check` signatures as quoted in §§1–3 |
| Integrated scratch: item 1 (admLe form + filter corollary), item 2 (`<`-filter def + identity), item 3 (UTC def + transfer) | `lake env lean ScratchFinal.lean` | **exit 0, no output (no errors/warnings)** |
| Axiom audit of integrated scratch (`#print axioms` ×4) | `lake env lean ScratchFinalAxioms.lean` | exit 0; all four: `depends on axioms: [propext, choice, Quot.sound]` |
| Item 1 split-hypothesis form (clean body) | `lake env lean ScratchSplit.lean` | exit 0, no output |
| Item 1 first attempt with deprecated `push_neg` | `lake env lean Scratch2OrdHalf.lean` | exit 0; 2× `push_neg has been deprecated` warnings (superseded by `push Not` in-tree) |
| Item 2 both filter presentations (`¬≤` and `<` + `filter_congr not_le.symm`) + `topChar_AB` | `lake env lean Scratch3TopChar.lean` | exit 0, no output (final version; earlier iterations reproduced the `DecidableEq` failure without `open Classical` and the `push_cast at h` mismatch, §§2.1–2.2) |
| Item 3 + reverse direction (`UTCHypFour_of_TopBlockHypFour`, iff) on `<`-filter variant | `lake env lean Scratch4UTC.lean` | exit 0; only `#check` output |
| **Actual in-tree file** | `lake env lean ProofGen\Erdos479\Phase34TopChar.lean` | **exit 0**; one warning: line 75 `haveI` style linter (`Try this: have̶I̵ … goal is a proposition, so have is preferred`, in the out-of-scope base-2 lemma `ordTwo_le_sub_one_of_mem`). No warnings on lines 38–64, 84–104, 126–134 |
| Axiom audit on a copy of the actual file (`#print axioms ordFour_eq_half_of_gt / cast_topMovingSumFour_eq / TopBlockHypFour_of_UTCHypFour`) | `lake env lean ActualPhase34Axioms.lean` | exit 0 (same line-75 warning); each: `depends on axioms: [propext, choice, Quot.sound]` — standard axioms only, no `sorryAx` |
| Bridge probe (§1.2) + reverse UTC on actual definitions, appended to a copy of the actual file | `lake env lean ActualBridge.lean` | exit 0 (same line-75 warning only) |

**Scope of evidence:** single-file `lake env lean` elaborates
`Phase34TopChar.lean` against prebuilt Phase 32 oleans; scratch results
above are exactly the snippets quoted. This is not a full `lake build`
(cf. recommendation 5), and no `sorry`/`admit`/custom axioms appear in
any checked snippet.

## 6. Bottom line

All three lead-plan items are **sound as implemented** in
`Phase34TopChar.lean`: the `t_p = 1` characterization (item 1) is a true,
fully proved arithmetic lemma whose proof correctly handles `Nat.div`
floors; the top character sum and cast identity (item 2) are correct in
the actual `¬ ≤`-filter form (the sketched `push_cast`/`sum_sub_distrib`
route is unnecessary and, copied literally, fails); and the UTC transfer
(item 3) is a correct two-rewrite `isLittleO_iff`/`Complex.norm_real`
argument with no sqrt step. The substantive cautions are downstream:
item 1 is an inclusion only, and `UTCHypFour` is `TopBlockHypFour`
repackaged in character form — formally equivalent, analytically still
open.
