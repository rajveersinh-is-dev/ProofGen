# Phase 31 (S3) — Dyadic Derivation Red Team: Audit of the Lead's Planned Formalization

Scope: base-4 (`Four`) track only, items 1–3 of the brief. Deliverable: this
file only. **No Lean files in the repo were edited, and no `lake build` was
run** (per brief: no Lean edits; scratch checks encouraged). All scratch
Lean lives outside the repo in the approved temp dir
(`C:\Users\davea\AppData\Local\Temp\opencode\phase31_s3_scratch.lean`,
importing `ProofGen.Erdos479.Phase30Split`) and is **not** a project proof
claim — it is compile evidence for lemma names/signatures and proof shapes
the lead can paste into `Phase31*.lean`.

Scratch verification: `lake env lean phase31_s3_scratch.lean` from the repo
root, **exit code 0**, no errors, no warnings reported. `#print axioms` on
all eight scratch theorems below: `[propext, choice, Quot.sound]` only
(standard; `choice` is the printer's display of `Classical.choice`). No
`sorryAx`, no custom axioms. Two probe files were also run; their exit-code-1
results are exactly the unknown-identifier errors quoted in §1/§2 (negative
evidence, §5).

## Verdict up front

| # | Item | Verdict |
|---|---|---|
| 1 | Dyadic partition identity + `maps_to` | **PASS — compiled end-to-end** (`dyadic_partitionFour`). Lead's guessed names `Nat.log2_le_log2` / `Nat.log2_mono` **do not exist**; correct name is `Nat.log_mono_right`. `+2` in the range is one bucket of slack (`+1` would suffice). The `ord = 0` junk case is a non-issue for `maps_to`. |
| 2 | `UniDyadicHyp ⇒ HTAD` (uniform dyadic bound summed over `j`) | **PASS, conditional on statement shape — compiled** (generic lemma + concrete corollary). `Finset.sum_le_card_nsmul` exists with the expected meaning. Two shape requirements: quantify `j ∈ range (…)` (or add the compiled vanishing lemma for the `∀ j` form), and write the factor as `((Nat.log 2 X + 2 : ℕ) : ℝ)`. `UniDyadicHyp` itself is **not** proved and is HTAD-strength uniform cancellation (§2.3). |
| 3 | Per-fixed-`d` free theorem | **PASS as stated (fixed `d`) — compiled** (`exactOrdHypFour_of_tendsto_mainFour`). The proof is Phase 30's `smallOrdHypFour_of_tendsto_mainFour` with exactly three token changes (§3). **FAIL if read uniformly in `d`** — and therefore it does **not** discharge `UniDyadicHyp` (§3.3). |

Net: the lead's formalization plan is sound bookkeeping. Items 1+2 give a
clean implication `UniDyadicHypFour k → HTADFour k`; item 3 gives free
fixed-`d` (and by the same token fixed-`j`) little-o statements. The honest
label for the package: **all content remains in `UniDyadicHyp`**, exactly as
Phase 30's fixed-`Y` split left all content in `LargeOrdHypFour`.

---

## 1. Dyadic partition identity

### 1.1 Statement audited (compiled verbatim in scratch)

```lean
noncomputable def dyadicSumFour (k : ℤ) (j X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => Nat.log 2 (ordFour p) = j),
    ((nuFour k p : ℝ) - mainTermFour k p)

theorem dyadic_partitionFour (k : ℤ) (X : ℕ) :
    nuSumFour k X - mainFour k X =
      ∑ j ∈ Finset.range (Nat.log 2 X + 2), dyadicSumFour k j X
```

Definitions referenced: `admLeFour`/`ordFour`/`nuFour`/`mainTermFour`/
`mainFour`/`nuSumFour` in `Phase15HDBridge.lean:44–95`;
`mem_admLeFour_iff` at `:108–110` (`p ∈ admLeFour k X ↔ p ≤ X ∧ p ∈
admissibleFourPrimes k`); `ordFour_pos_of_mem_admFour` at `:130–141`;
`admissibleFourPrimes` in `Phase9PrimePairConstruction.lean:40–41`
(`p.Prime ∧ 2 < p ∧ ¬(p:ℤ) ∣ k ∧ orderOf (k:ZMod p) = orderOf (4:ZMod p)`).

### 1.2 `maps_to`: `ordFour p ≤ X` — lead's route is correct, one-step version exists

Compiled lemma (`ordFour_le_of_mem_admLeFour`): for `p ∈ admLeFour k X`,
`ordFour p ≤ X`. Working proof skeleton, all names `#check`-verified:

1. `mem_admLeFour_iff.mp hp` gives `p ≤ X` and admissibility; destructuring
   admissibility gives `hpPrime : p.Prime`, `2 < p`. Install the instance
   the Fermat lemmas need: `have : Fact p.Prime := ⟨hpPrime⟩`.
2. `(4 : ZMod p) ≠ 0`: copy the existing proof at
   `Phase15HDBridge.lean:135–139` verbatim (`ZMod.natCast_eq_zero_iff`,
   `hpPrime.dvd_of_dvd_pow`, `Nat.prime_dvd_prime_iff_eq hpPrime
   Nat.prime_two`, using `p ≠ 2` from `2 < p`). This is the `p ∤ 4` step;
   admissibility (`2 < p`, `p` prime) is exactly what it needs.
3. Divisibility — the one-step lemma the lead was reaching for via
   `ZMod.pow_card_sub_one_eq_one` + `orderOf_dvd_iff_pow_eq_one`:
   **`ZMod.orderOf_dvd_card_sub_one : a ≠ 0 → orderOf a ∣ p - 1`**
   (`[Fact p.Prime]` instance-implicit). It is already used in-repo at
   `Phase15HDBridge.lean:140` inside `ordFour_pos_of_mem_admFour`, so the
   `ordFour p ∣ p - 1` type ascription (unfolding the `ordFour` def) is
   known to elaborate. Result: `ordFour p ≤ p - 1` by
   `Nat.le_of_dvd (Nat.sub_pos_of_lt hpPrime.one_lt)`, then `≤ p ≤ X` by
   `omega`. (The compiled proof goes via `p - 1` directly; `omega` closes
   `ordFour p ≤ X` from `ordFour p ≤ p - 1` and `p ≤ X`.)
4. Log monotonicity: **`Nat.log_mono_right : n ≤ m → Nat.log b n ≤ Nat.log b m`**
   — no side condition on `b`. Hence `Nat.log 2 (ordFour p) ≤ Nat.log 2 X`,
   and `Finset.mem_range` + `omega` put it in
   `Finset.range (Nat.log 2 X + 2)`.

Lemma-name verdicts for this step (probe-compiled):

| Lead's guess / alternative | Status |
|---|---|
| `Nat.log2_le_log2` | **✗ unknown identifier** |
| `Nat.log2_mono` | **✗ unknown identifier** |
| `Nat.log_mono_right` | **✓ exists**, signature above; use this |
| `Nat.log_mono_left` | ✗ unknown (and irrelevant — that's monotonicity in the base) |
| `Nat.log2_eq_log_two : n.log2 = Nat.log 2 n` | ✓ exists, but **not** `rfl` (probe: `rfl` fails). If the lead writes `Nat.log2`, a rewrite by this lemma is needed before `Nat.log_mono_right` applies. Recommendation: write `Nat.log 2` everywhere, as in the audited def. |
| `ZMod.orderOf_dvd_card_sub_one` | **✓ exists**, one-step `ordFour p ∣ p - 1` (preferred) |
| `ZMod.pow_card_sub_one_eq_one` + `orderOf_dvd_iff_pow_eq_one` | ✓ both exist (signatures confirmed); two-step detour, unnecessary |
| `orderOf_le_card_univ : orderOf x ≤ Fintype.card G` | ✓ exists for `[Monoid G] [Fintype G]`; applied to `ZMod p` + `ZMod.card` gives `≤ p` — enough, but the dvd route is cleaner and already in-repo |

### 1.3 The partition sum itself

Compiled proof is three lines after unfolding:

```lean
  unfold dyadicSumFour nuSumFour mainFour
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_fiberwise_of_maps_to
    (s := admLeFour k X) (t := Finset.range (Nat.log 2 X + 2))
    (g := fun p => Nat.log 2 (ordFour p))
    (fun p hp => log2_ordFour_mem_range hp) _).symm
```

- **`Finset.sum_fiberwise_of_maps_to`** ✓ confirmed:
  `(∀ i ∈ s, g i ∈ t) → ∀ f, ∑ j ∈ t, ∑ i ∈ s.filter (fun i => g i = j), f i = ∑ i ∈ s, f i`.
  The filter predicate in `dyadicSumFour` must be written in the form
  `fun p => Nat.log 2 (ordFour p) = j` (value `= j`, this orientation) to
  match `g i = j` definitionally; supplying `(g := …)` explicitly removes
  any unification friction (as in the compiled proof).
- **`Finset.sum_sub_distrib`** ✓ confirmed: `∑ x, (f x - g x) = ∑ f - ∑ g`;
  used reversed, exactly as in `Phase30Split.lean:51` (`small_add_largeOrdFour`).
- The `unfold` of the Phase 15 defs from a downstream module worked in
  scratch (they are plain defs, not irreducible) — same pattern as
  `Phase30Split.lean:50`.

### 1.4 Edge cases and slack (all checked against the compiled proof)

- **`ordFour p = 0` junk:** non-issue for `maps_to`. `Nat.log_mono_right`
  is unconditional, and `Nat.log 2 0 = 0` lies in the range anyway; no
  positivity hypothesis is needed for item 1.
  `ordFour_pos_of_mem_admFour` (`Phase15HDBridge.lean:130`, applied to
  `(mem_admLeFour_iff.mp hp).2`) is available if wanted elsewhere, and
  *is* needed in item 3's positivity step — but do not add it as a
  hypothesis to the item-1 lemmas.
- **The `+2` is slack.** `maps_to` actually lands in
  `Finset.range (Nat.log 2 X + 1)`, since `log ≤ log 2 X < log 2 X + 1`.
  The top bucket `j = Nat.log 2 X + 1` is always empty. Harmless — but
  note the range size and the item-2 factor must stay matched (§2.2);
  the compiled pair is `(range (·+2), factor ·+2)`.
- **`j = 0` bucket** collects `ordFour p = 1` (e.g. `p = 3`-type primes
  when admissible): `Nat.log 2 1 = 0`. Included correctly; no special case.
- **`X = 0, 1`:** no case split needed; `admLeFour k X` is empty there
  (`p ≤ X` vs `2 < p`), and the fiberwise argument is uniform in `X`.
  The compiled theorem quantifies over all `X : ℕ` with no side conditions.

**Item 1 verdict: PASS.** Formalize exactly as compiled
(`ordFour_le_of_mem_admLeFour` → `log2_ordFour_le_of_mem_admLeFour` →
`log2_ordFour_mem_range` → `dyadic_partitionFour`). Est. ~45 lines
including the `h4ne` copy.

---

## 2. `UniDyadicHyp ⇒ HTAD`

### 2.1 Statement audited (compiled verbatim in scratch)

```lean
def UniDyadicHypFour (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in Filter.atTop,
    ∀ j ∈ Finset.range (Nat.log 2 X + 2),
      ‖dyadicSumFour k j X‖ * ((Nat.log 2 X + 2 : ℕ) : ℝ) ≤ ε * mainFour k X
```

and the implication was compiled at two levels: a fully generic lemma
(`isLittleO_sum_range_of_uniform`, sequences `A : ℕ → ℕ → ℝ`,
`M : ℕ → ℝ` with `0 ≤ M X`, `N : ℕ → ℕ` with `0 < N X`, hypothesis
`∀ ε > 0, ∀ᶠ X, ∀ j ∈ range (N X), ‖A j X‖ * (N X : ℝ) ≤ ε * M X`,
conclusion `IsLittleO atTop (fun X => ∑ j ∈ range (N X), A j X) M`), and
the concrete corollary `HTADFour_of_uniDyadicHypFour` obtained by
instantiating `A := dyadicSumFour k`, `N := fun X => Nat.log 2 X + 2`,
`M := mainFour k` and rewriting with `dyadic_partitionFour` under a
`funext`. Both compile; axioms standard only.

### 2.2 Proof-step audit (each name `#check`-verified in scratch)

| Step | Lemma | Status / note |
|---|---|---|
| Unpack little-o | `Asymptotics.isLittleO_iff : f =o[l] g ↔ ∀ ⦃c⦄, 0 < c → ∀ᶠ x, ‖f x‖ ≤ c * ‖g x‖` | ✓ exact name/form (same as `Phase30Split.lean:91`) |
| Triangle inequality | `norm_sum_le` | ✓ |
| Sum ≤ card • bound | **`Finset.sum_le_card_nsmul`** | **✓ exists**, explicit args `(s) (f) (n) (h : ∀ x ∈ s, f x ≤ n) : s.sum f ≤ s.card • n`. Lead's recollection correct. |
| Per-`j` division | `le_div_iff₀ : 0 < c → (a ≤ b / c ↔ a * c ≤ b)` | ✓; `(le_div_iff₀ hNpos).mpr (hX j hj)` closes `‖A j X‖ ≤ ε * M X / (N X : ℝ)` directly from the hypothesis |
| `card • x` on `ℝ` | `Finset.card_range`, `nsmul_eq_mul` | ✓; gives `↑(N X) * (ε * M X / ↑(N X))` |
| Cancellation | `div_mul_cancel₀ : b ≠ 0 → a / b * b = a` after `mul_comm` | ✓ compiled. **Trap found:** `mul_div_cancel_left₀` has shape `a * b / a = b` (parsed `(a*b)/a`) and does **not** rewrite the goal's `a * (b / a)` — this exact rewrite failed in first scratch iteration; `mul_comm` + `div_mul_cancel₀` (or `le_of_eq` of that calc) is the working form. |
| `‖mainFour‖ = mainFour` | `Real.norm_eq_abs`, `abs_of_nonneg mainFour_nonneg` | ✓ (`mainFour_nonneg`, `Phase15HDBridge.lean:422`; in scratch used as `fun X => mainFour_nonneg`). Only needed for this conversion; the generic lemma takes it as hypothesis `hM`. |
| `0 < ((N X : ℕ) : ℝ)` | `exact_mod_cast hN X` | ✓. Concrete `N X = Nat.log 2 X + 2`: `fun X => by omega` discharges `0 < N X` (the `Nat.log` atom is ≥ 0) — compiled. |

Three shape requirements (deviations cost extra lemmas, none fatal):

1. **`∀ j ∈ range` vs `∀ j`.** The summation argument applies the
   hypothesis only at `j ∈ range (N X)`. If `UniDyadicHypFour` is stated
   with plain `∀ j`, the derivation needs one extra compiled lemma:
   buckets outside the range vanish
   (`dyadicSumFour_eq_zero_of_not_mem_range`, via
   `Finset.filter_false_of_mem` ✓ confirmed + the item-1 `maps_to`
   contrapositive), after which `0 ≤ ε * mainFour k X` by
   `mul_nonneg (le_of_lt hε) mainFour_nonneg`. Scratch compiled
   `uniDyadicHypFour_all_iff_range : (∀-j form) ↔ (range form)` —
   both directions, standard axioms. Recommendation: state the range
   form; keep the vanishing lemma only if the `∀ j` form is preferred
   for downstream consumers.
   *Concordance:* `ProofGen/Erdos479/Phase31Dyadic.lean` (present,
   untracked, at audit time; read-only for S3 — not edited or compiled
   here) states `UniDyadicHypFour` at `:216–218` in the `∀ j : ℕ` form
   with the recommended `((Nat.log 2 X + 2 : ℕ) : ℝ)` cast. That form
   needs the compiled vanishing lemma above (or the range-form switch)
   before the §2.2 summation applies; its cast spelling needs no bridge.
2. **Cast spelling.** Write the factor as `((Nat.log 2 X + 2 : ℕ) : ℝ)`
   so it is syntactically `↑(N X)`, matching `Finset.card_range` +
   `nsmul_eq_mul` output with no push_cast step. The alternative
   `(Nat.log 2 X : ℝ) + 2` spelling was **not** compiled in this audit;
   expect one `push_cast` bridge — avoid creating that friction.
3. **`ε` must be positive-quantified** (`∀ ε, 0 < ε → …`), matching
   `isLittleO_iff`'s implicit `{c}` with `0 < c`. A `∀ ε` (incl. `≤ 0`)
   version would force every bucket to be eventually `0` at `ε = 0` —
   unprovable and certainly not intended.

Also confirmed by compilation: **no `Tendsto (mainFour k)` hypothesis is
needed** for item 2 (contrast item 3). The argument is eventual and
pointwise in `X`; small-`X` vacuity (e.g. `mainFour k X = 0` forcing
buckets to vanish) is inside the hypothesis, not the derivation.

### 2.3 What item 2 does *not* do — scope warning

`UniDyadicHypFour` is a **hypothesis**, and a strong one: uniformity in
`j` up to `j ≈ log₂ X` with threshold `X₀(ε)` independent of `j`. The
compiled implication is
`UniDyadicHypFour k → HTADFour k` and nothing more. In particular:

- Per-fixed-`j` little-o statements (item 3's method with
  `ordFour p < 2^{j+1}` in place of `ordFour p = d`) do **not** imply
  `UniDyadicHypFour`: the quantifier order differs
  (`∀ j, ∀ᶠ X, …` vs `∀ ε, ∀ᶠ X, ∀ j, …`). This is the same
  fixed-vs-growing threshold gap Phase 30 documented for `Y` vs
  `Y = X^θ`.
- Bucket `j` aggregates `2^j` distinct orders `d ∈ [2^j, 2^{j+1})`;
  item 3's bounds grow with `d` (§3.3), so no free uniform bound is
  available. `UniDyadicHypFour` should be doc-labelled HTAD-strength
  uniform dyadic cancellation, not a technicality.

**Item 2 verdict: PASS as an implication, compiled generic + concrete.**
Formalize the generic lemma (it is ~25 lines and reusable) plus the
corollary via `dyadic_partitionFour`; state `UniDyadicHypFour` in the
range/cast form above.

---

## 3. Per-fixed-`d` free theorem

### 3.1 Statement audited (compiled verbatim in scratch)

```lean
noncomputable def exactOrdSumFour (k : ℤ) (d X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ordFour p = d),
    ((nuFour k p : ℝ) - mainTermFour k p)

theorem exactOrd_filter_subset_Iic (k : ℤ) (d X : ℕ) :
    (admLeFour k X).filter (fun p => ordFour p = d) ⊆ Finset.Iic (4 ^ d)

theorem exactOrdHypFour_of_tendsto_mainFour {k : ℤ}
    (hm : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop) (d : ℕ) :
    Asymptotics.IsLittleO Filter.atTop (exactOrdSumFour k d) (mainFour k)
```

### 3.2 Diff vs `Phase30Split.smallOrdHypFour_of_tendsto_mainFour` (`Phase30Split.lean:60–100`)

The lead's claim — "same proof with `=` replacing `≤`" — is **verified
by compilation**. The complete list of changes from the Phase 30 proof:

1. Filter predicate: `ordFour p ≤ Y` → `ordFour p = d` (so `hord : ordFour p = d`).
2. Bound constant: `C := ∑ p ∈ Finset.Iic (4 ^ Y), …` → `Finset.Iic (4 ^ d)`.
3. The `hle2` step (`Phase30Split.lean:87`):
   `Nat.pow_le_pow_right (by norm_num) hord` with `hord : ordFour p ≤ Y`
   becomes `Nat.pow_le_pow_right (by norm_num) (le_of_eq hord)` with
   `hord : ordFour p = d` (`le_of_eq : a = b → a ≤ b`).

Everything else is token-identical and compiled unchanged: the
`hdvd` block `p ∣ 4 ^ ordFour p - 1` via `pow_orderOf_eq_one _`,
`Nat.cast_sub (Nat.one_le_pow _ _ …)`, `push_cast`, `ZMod.natCast_eq_zero_iff`
(`Phase30Split.lean:78–84`); the positivity side-goal for `Nat.le_of_dvd`
via `Nat.pow_le_pow_right (1 ≤ 4) (ordFour_pos_of_mem_admFour …)`
(`:85–86`); `Finset.sum_le_sum_of_subset_of_nonneg` + `norm_sum_le`
bounding (`:69–90`); and the little-o tail (`:91–100`:
`Asymptotics.isLittleO_iff`, `hm.eventually_gt_atTop (C / c)`,
`div_lt_iff₀ hc`, `mainFour_nonneg`). In scratch the subset step is
factored as the standalone `exactOrd_filter_subset_Iic` (identical
argument), and the `omega` finish `p ≤ 4 ^ ordFour p - 1 ≤ 4 ^ d`
works from `hle`/`hle2` exactly as in Phase 30.

Edge case **`d = 0`**: no special case needed in Lean. The per-element
proof derives `0 < 4 ^ ordFour p - 1` from
`ordFour_pos_of_mem_admFour` (admissibility), valid whatever `d` is;
mathematically the filter is empty for `d = 0` over admissible primes,
but the proof never needs to detect that.

Names confirmed in this step (all already exercised by Phase 30's
compiled proof, re-confirmed here): `pow_orderOf_eq_one`,
`Nat.le_of_dvd`, `Nat.pow_le_pow_right`, `ordFour_pos_of_mem_admFour`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Filter.Tendsto.eventually_gt_atTop`
(via `hm.eventually_gt_atTop`), `div_lt_iff₀`.

### 3.3 Scope warning — fixed `d` only

The compiled theorem quantifies `d` **outside** the little-o (any fixed
`d`, threshold in `X` may depend on `d` through `C(d)`, a sum over
`Finset.Iic (4 ^ d)`). Consequences the lead must not blur:

- Summing the free statements over the `2^j` values of `d` in dyadic
  bucket `j` gives a bound whose constant grows with `j` (crudely, a sum
  of `C(d)` for `d < 2^{j+1}`), and the "eventually constant" threshold
  for order `d` is `X ≳ 4^d` — vacuous when `d ≳ log₄ X`. Neither yields
  `UniDyadicHypFour`, whose `j` ranges up to `log₂ X` with a
  `j`-independent threshold.
- The honest parallel statement ("fixed `j` dyadic bucket is little-o of
  Main given Main→∞") *would* follow by the same method
  (`ordFour p < 2^{j+1} ⇒ p ≤ 4^{2^{j+1}}`), but was not compiled in
  this audit and, per the quantifier point above, would still not
  discharge item 2. Do not label any fixed-`d`/fixed-`j` result as
  progress toward `UniDyadicHyp`.

**Item 3 verdict: PASS as a fixed-`d` theorem, compiled.** Recommended
names as in the scratch (`exactOrdSumFour`, `exactOrd_filter_subset_Iic`,
`exactOrdHypFour_of_tendsto_mainFour`), ~55 lines, factored subset lemma
preferred over inlining.

---

## 4. Combined picture

What the three compiled pieces assemble to:

```
fixed d:  exactOrd =o(Main)            [item 3, given Main → ∞]   — free, no uniformity
hypothesis: UniDyadicHypFour k          [uniform in j ≈ log₂ X]     — ASSUMED, HTAD-strength
items 1+2: UniDyadicHypFour k ⇒ HTADFour k                          — bookkeeping, no Tendsto needed
```

No circularity was found: item 1 uses only `mem_admLeFour_iff` +
Fermat divisibility; item 2 uses only item 1 + finite-sum inequalities +
`mainFour_nonneg`; item 3 uses only Phase 30's argument + `ordFour_pos`.
The one place content hides is the statement of `UniDyadicHypFour`
itself, which should be documented as such (cf. `Phase30Split.lean:20–22`
docstring honesty for the fixed-`Y` package).

Base-2 twins were **not** audited or compiled (brief items are written in
`Four` names throughout). The analogous statements would need
`ordTwo p ∣ p - 1` via `(2 : ZMod p) ≠ 0`; `Phase30Split.lean:139–182`
shows the base-2 small-ord proof has the same shape, but dyadic/`exactOrd`
base-2 versions are extrapolations, not verified here.

## 5. Scratch evidence log

- File: `C:\Users\davea\AppData\Local\Temp\opencode\phase31_s3_scratch.lean`
  (`module`, `public import ProofGen.Erdos479.Phase30Split`, namespace
  `ProofGen.Erdos479`). Contains, in order:
  `dyadicSumFour`, `exactOrdSumFour`, `UniDyadicHypFour` (defs);
  `ordFour_le_of_mem_admLeFour`, `log2_ordFour_le_of_mem_admLeFour`,
  `log2_ordFour_mem_range`, `dyadic_partitionFour`,
  `dyadicSumFour_eq_zero_of_not_mem_range`, `isLittleO_sum_range_of_uniform`,
  `HTADFour_of_uniDyadicHypFour`, `uniDyadicHypFour_all_iff_range`,
  `exactOrd_filter_subset_Iic`, `exactOrdHypFour_of_tendsto_mainFour`.
- Command: `lake env lean "C:\Users\davea\AppData\Local\Temp\opencode\phase31_s3_scratch.lean"`
  → **exit 0**, no diagnostics except the eight `#print axioms` outputs,
  each `[propext, choice, Quot.sound]`.
- Probe 1 (`phase31_s3_probe.lean`, exit 1): printed confirmed signatures
  for `Finset.sum_fiberwise_of_maps_to`, `Finset.sum_le_card_nsmul`,
  `Nat.log_mono_right`, `ZMod.orderOf_dvd_card_sub_one`,
  `ZMod.pow_card_sub_one_eq_one`, `orderOf_dvd_iff_pow_eq_one`,
  `orderOf_le_card_univ`, `le_div_iff₀`, `Asymptotics.isLittleO_iff`;
  error: `Nat.log_mono_left` unknown identifier.
- Probe 2 (`phase31_s3_probe2.lean`, exit 1): errors:
  `Nat.log2_mono` unknown, `Nat.log2_le_log2` unknown,
  `Nat.log2 n = Nat.log 2 n` is **not** `rfl` (type mismatch);
  confirmed `Nat.log2_eq_log_two`, `Finset.filter_false_of_mem`,
  `div_mul_cancel₀`, `Finset.card_range`, `nsmul_eq_mul`,
  `ZMod.card p = p` (with `[Fact p.Prime]`).
- One intermediate scratch failure (since fixed, recorded in §2.2 as the
  `mul_div_cancel_left₀` shape trap) is the only error encountered in the
  main file across iterations.

Not done here: full `lake build` (no repo Lean changed); base-2 analogues;
any numerical/mathematical assessment of `UniDyadicHypFour`'s truth or
plausibility (outside brief — this audit covers formalizability only).

Files: this report is the sole deliverable,
`research/phase31/PHASE31_DYADIC_REDTEAM.md`. Scratch files remain in the
temp dir above, uncommitted.
