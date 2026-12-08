# Phase 20 (S1) — RPow Bridge Auditor: `AbcConjecture ⇒ AbcPow10`

**Scope.** Deliverable is this report only. No repo `.lean` files were
edited. All Lean below was scratch-compiled via `lake env lean --stdin`
(PowerShell, `$OutputEncoding` = UTF-8-no-BOM) on standalone input with
imports `Mathlib.Analysis.SpecialFunctions.Pow.Real` +
`Mathlib.RingTheory.Radical.NatInt`; this is **not** a project
`lake build`, and no project theorem is claimed proved here (AGENTS §3).
Every theorem in §2 was additionally axiom-audited (§7): only
`[propext, Classical.choice, Quot.sound]`, no `sorryAx`, no custom axioms.

**Inputs read first:** `ProofGen/Erdos479/Phase19ABC.lean` in full
(`AbcPow10` at lines 40–43, under `open UniqueFactorizationMonoid` at
line 36; consumer `omegaFour_pos_eventually_of_abcPow10` at line 102),
`research/phase19/PHASE19_ABC_PROOF.md` §3 (bridge sketch, lines 271–283),
`research/phase19/PHASE19_ABC_STATEMENT_DESIGN.md` §2.1/§5-G4 (proposed
`AbcConjecture`, bridge marked uncompiled there).

## 0. Verdict

- **`AbcConjecture` as stated in §1 elaborates** (exit 0). The exponent
  `^ (1 + ε)` at `ℝ × ℝ` is `Real.rpow`; triples are `ℕ`, coprimality is
  `Nat.Coprime a b`, `C : ℝ` is uniform in the triple, no positivity on
  `C` is assumed (handled in the bridge by `max C 1`).
- **Bridge `AbcConjecture ⇒ AbcPow10` COMPILES** (§2, exit 0, no output):
  specialize at `ε = 1/10`, replace `C` by `C₁ = max C 1`, raise to the
  10th power in `ℝ`, rewrite `(R^(11/10))^10 = R^11` in one lemma step,
  and take `C₀ = Nat.ceil (C₁^10)` (notation `⌈C₁^10⌉₊`).
- **Radical positivity is a non-issue, twice over** (§3.3): Mathlib's
  `Nat.radical_pos : ∀ n, 0 < radical n`, and the bridge in fact only
  needs `(rad … : ℝ) ≥ 0`.
- **Recommendation (§5):** keep `AbcPow10` as the hypothesis of the main
  theorem (a weaker hypothesis ⇒ stronger conditional theorem, and it is
  already the consumed form in `Phase19ABC.lean`); add `AbcConjecture`
  for fidelity plus the bridge theorem. `AbcAtTenth` (the `ε = 1/10`
  `rpow` form) is an optional named intermediate — the real work is the
  hypothesis-shape lemma `abcPow10_of_forall_rpow`, which needs no new
  definition.

## 1. Definitions

```lean
/-- Full abc, ℕ triples, real `rpow` exponent. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)
```

This is Phase 19 S1's §2.1 statement verbatim (fully qualified radical;
`Nat.radical` does not exist — Phase 19 S1 §2.3 probe). `0 < c` is
derived from `0 < a` and `a + b = c`, not assumed.

`AbcPow10` is **already defined** in `Phase19ABC.lean:40-43` (identical
statement, unqualified `radical` under the `open`). Do not redefine it
on integration (§6); §2 below includes it only so the scratch block is
standalone.

`AbcAtTenth` (candidate intermediate, §5):

```lean
/-- The ε = 1/10 instance in real-`rpow` form (candidate intermediate). -/
def AbcAtTenth : Prop :=
  ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ ((11 : ℝ) / 10)
```

## 2. Compiled bridge code (verbatim, exit 0)

This exact block (standalone `import`s; for project integration convert
to the `module`/`public import` style, §6) was piped to
`lake env lean --stdin` and exited 0 with no output and no `sorry`
warning. A second run with `#print axioms` appended gave, for all five
theorems, only `[propext, Classical.choice, Quot.sound]` (§7).

```lean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Radical.NatInt
namespace ProofGen.Erdos479

/-- Full abc, ℕ triples, real `rpow` exponent. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

/-- The ε = 1/10 instance of abc in integer-power form (as in Phase19ABC). -/
def AbcPow10 : Prop :=
  ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 10 ≤ C₀ * (UniqueFactorizationMonoid.radical (a * b * c)) ^ 11

/-- The ε = 1/10 instance in real-`rpow` form (candidate intermediate). -/
def AbcAtTenth : Prop :=
  ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ ((11 : ℝ) / 10)

theorem rpow_eleven_tenths_pow_ten {R : ℝ} (hR : 0 ≤ R) :
    (R ^ ((11 : ℝ) / 10)) ^ 10 = R ^ 11 := by
  rw [← Real.rpow_mul_natCast hR ((11 : ℝ) / 10) 10]
  norm_num [Real.rpow_natCast]

theorem abcPow10_of_forall_rpow {C : ℝ}
    (hC : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ ((11 : ℝ) / 10)) :
    AbcPow10 := by
  set C₁ : ℝ := max C 1 with hC₁def
  have hC₁pos : (0 : ℝ) < C₁ := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hCge : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C₁ * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ ((11 : ℝ) / 10) := by
    intro a b c ha hb hab hcop
    exact le_trans (hC a b c ha hb hab hcop)
      (mul_le_mul_of_nonneg_right (le_max_left C 1)
        (Real.rpow_nonneg (by positivity) _))
  refine ⟨Nat.ceil (C₁ ^ 10), Nat.ceil_pos.mpr (pow_pos hC₁pos 10),
    fun a b c ha hb hab hcop => ?_⟩
  have hRnn : (0 : ℝ) ≤ ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) := by positivity
  have hle := hCge a b c ha hb hab hcop
  have hpow10 : (c : ℝ) ^ 10 ≤
      (C₁ * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ ((11 : ℝ) / 10)) ^ 10 :=
    pow_le_pow_left₀ (by positivity) hle 10
  rw [mul_pow, rpow_eleven_tenths_pow_ten hRnn] at hpow10
  have hC₁le : C₁ ^ 10 ≤ ((Nat.ceil (C₁ ^ 10) : ℕ) : ℝ) := Nat.le_ceil _
  have hfinal : (c : ℝ) ^ 10 ≤ ((Nat.ceil (C₁ ^ 10) : ℕ) : ℝ) *
      (((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ)) ^ 11 :=
    le_trans hpow10 (mul_le_mul_of_nonneg_right hC₁le (pow_nonneg hRnn 11))
  exact_mod_cast hfinal

theorem abcPow10_of_abcAtTenth (h : AbcAtTenth) : AbcPow10 := by
  obtain ⟨C, hC⟩ := h
  exact abcPow10_of_forall_rpow hC

theorem abcAtTenth_of_abcConjecture (h : AbcConjecture) : AbcAtTenth := by
  obtain ⟨C, hC⟩ := h (1 / 10) (by norm_num)
  refine ⟨C, fun a b c ha hb hab hcop => ?_⟩
  have hexp : (1 : ℝ) + 1 / 10 = (11 : ℝ) / 10 := by norm_num
  rw [hexp] at hC
  exact hC a b c ha hb hab hcop

theorem abcPow10_of_abcConjecture (h : AbcConjecture) : AbcPow10 := by
  obtain ⟨C, hC⟩ := abcAtTenth_of_abcConjecture h
  exact abcPow10_of_forall_rpow hC

end ProofGen.Erdos479
```

## 3. Proof walkthrough (each tasked concern)

### 3.1 `C ≤ 0` cases

`C₁ := max C 1` (line `set C₁ …`). Then `C ≤ C₁` is `le_max_left C 1`
and `0 < C₁` is `lt_of_lt_of_le one_pos (le_max_right C 1)`. Widening
`C` to `C₁` in the hypothesis costs only `Real.rpow_nonneg` (base is a
nat cast, `by positivity`): `mul_le_mul_of_nonneg_right`. No case split
on the sign of `C` is needed; a negative `C` from `AbcConjecture` at
some `ε` would make its own hypothesis vacuous-to-false on large
triples, but the bridge only needs the bound with `C₁ ≥ C`. Then
`C₁^10 > 0` by `pow_pos hC₁pos 10`, which is exactly the side condition
for `Nat.ceil_pos.mpr` giving `0 < Nat.ceil (C₁^10)`, discharging
`AbcPow10`'s `0 < C₀`.

### 3.2 Raising to the 10th power and the `rpow` identity

Monotonicity of the **nat** power on `ℝ≥0`:
`pow_le_pow_left₀ (0 ≤ (c:ℝ)) hle 10` — note this is *not*
`Real.rpow_le_rpow` (that lemma exists, §4, but is unnecessary here;
raising an `rpow` inequality to a nat power needs no `rpow`
monotonicity). `mul_pow` splits `(C₁ * R^(11/10))^10 = C₁^10 *
(R^(11/10))^10`, and the helper
`rpow_eleven_tenths_pow_ten : (R^((11:ℝ)/10))^10 = R^11` (nat powers on
both outer sides) closes the exponent algebra:

```lean
  rw [← Real.rpow_mul_natCast hR ((11 : ℝ) / 10) 10]
  norm_num [Real.rpow_natCast]
```

`Real.rpow_mul_natCast hR y n : R ^ (y * ↑n) = (R ^ y) ^ n` rewrites the
goal's LHS to `R ^ ((11/10) * ↑10)`; `norm_num [Real.rpow_natCast]`
then simplifies `(11/10) * (10:ℝ)` to `((11:ℕ):ℝ)` and
`Real.rpow_natCast` turns `R ^ ((11:ℕ):ℝ)` into the nat power `R^11`.
(An alternative two-line proof via `Real.rpow_natCast` +
`Real.rpow_mul` also compiles standalone, §4/§7.)

### 3.3 Could `rad` be 0? — no, and it would not matter

Two independent answers:

1. **Mathlib convention:** `#check @Nat.radical_pos` gives
   `∀ (n : ℕ), 0 < UniqueFactorizationMonoid.radical n` — for *all* `n`
   (at `n = 0`, `primeFactors 0 = ∅` and the empty product is `1`). For
   the triples here `a*b*c > 0` anyway.
2. **The proof needs less:** every `rpow`/`pow` step only assumes
   `0 ≤ (rad … : ℝ)` (`hRnn`, by `positivity` from the nat cast).
   `Real.rpow_mul_natCast`'s hypothesis is `0 ≤ x`;
   `Real.rpow_nonneg`'s is `0 ≤ x`. There is no division by `R` and no
   `Real.log` anywhere in the bridge. So even a hypothetical `R = 0`
   would pass through the chain (the hypothesis would then force
   `c = 0`, contradicting `c ≥ a ≥ 1` — vacuously fine).

### 3.4 Choosing `C₀ : ℕ` and casting back

`C₀ := Nat.ceil (C₁^10)`; `Nat.le_ceil _ : C₁^10 ≤ ↑(Nat.ceil (C₁^10))`
and `mul_le_mul_of_nonneg_right … (pow_nonneg hRnn 11)` give
`(c:ℝ)^10 ≤ (C₀:ℝ) * ((rad … :ℕ):ℝ)^11` in `ℝ`. The final
`exact_mod_cast hfinal` converts `((c^10 : ℕ):ℝ)`, `((C₀ * rad^11 : ℕ):ℝ)`
back to the `ℕ` goal (cast lemmas for `pow`/`mul` are handled by
`norm_cast` machinery). An `exists_nat_gt` variant
(`obtain ⟨N, hN⟩ := exists_nat_gt (C₁^10)`, take `C₀ := N + 1`) was also
scratch-elaborated for the core lemma (§7, V1 run); the `Nat.ceil`
choice above is presented because it is direct (no `+1` slop, no
nat-succ cast) and matches the task's suggested `⌈C^10⌉₊`.

### 3.5 Specializing `AbcConjecture`

`h (1/10) (by norm_num)` gives the `ε = 1/10` instance with exponent
`1 + 1/10`; `hexp : (1:ℝ) + 1/10 = 11/10 := by norm_num` rewrites it to
the `AbcAtTenth`/core-lemma shape. That is the whole of
`abcAtTenth_of_abcConjecture` (6 lines).

## 4. Exact lemma names (all `#check`-verified this session; signatures as elaborated)

From `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean`:

| Name | Signature | Used? |
|---|---|---|
| `Real.rpow_mul_natCast` (line 520) | `{x} → 0 ≤ x → ∀ (y : ℝ) (n : ℕ), x ^ (y * ↑n) = (x ^ y) ^ n` | **Yes** — the `(R^(11/10))^10 = R^11` step (backwards) |
| `Real.rpow_natCast` (line 61, `@[simp, norm_cast]`) | `∀ (x : ℝ) (n : ℕ), x ^ (↑n) = x ^ n` | **Yes** — inside `norm_num [...]` finishing the helper |
| `Real.rpow_mul` (line 414) | `{x} → 0 ≤ x → ∀ (y z : ℝ), x ^ (y * z) = (x ^ y) ^ z` | Alternative route (compiles, §7): `rw [← Real.rpow_natCast, ← Real.rpow_mul hR]; norm_num` proves the helper. Not in §2 code. |
| `Real.rpow_nonneg` | `0 ≤ x → ∀ (y : ℝ), 0 ≤ x ^ y` | **Yes** — widening `C` to `C₁` |
| `Real.rpow_le_rpow` (line 550) | `0 ≤ x → x ≤ y → 0 ≤ z → x ^ z ≤ y ^ z` | Exists; **not used** (nat-power monotonicity suffices) |
| `Real.rpow_pow_comm` (line 420) | `0 ≤ x → ∀ (y) (n), (x ^ y) ^ n = (x ^ n) ^ y` | Exists; not needed |
| `Real.pow_rpow_inv_natCast` (509) / `Real.rpow_inv_natCast_pow` (513) | `(x ^ n) ^ (↑n)⁻¹ = x` / `(x ^ (↑n)⁻¹) ^ n = x` (needs `n ≠ 0`) | Exist; wrong shape here (inverse exponent), not used |
| `Real.rpow_nat_inv_pow_nat` | — | **Does not exist**: probe with correct imports → `Unknown constant Real.rpow_nat_inv_pow_nat` (§7). Do not use this name. |

Other names used in §2 (each exercised by the compiling run):
`pow_le_pow_left₀ : 0 ≤ a → a ≤ b → ∀ n, a ^ n ≤ b ^ n`;
`mul_pow : (a * b) ^ n = a ^ n * b ^ n`;
`mul_le_mul_of_nonneg_right`; `pow_pos`; `pow_nonneg`;
`le_max_left/right`; `lt_of_lt_of_le one_pos`;
`Nat.ceil`, `Nat.le_ceil : ∀ (a), a ≤ ↑⌈a⌉₊`,
`Nat.ceil_pos : 0 < ⌈a⌉₊ ↔ 0 < a`;
`Nat.radical_pos : ∀ (n : ℕ), 0 < radical n` (checked; not needed, §3.3);
`exists_nat_gt : ∀ (x), ∃ n, x < ↑n` (checked; alternate `C₀` choice, §3.4).

Import note (evidence): with only
`Mathlib.RingTheory.Radical.NatInt` imported, `#check @Real.rpow_mul`,
`@Real.rpow_natCast`, `@Real.rpow_nonneg`, `@Nat.ceil`, `@exists_nat_gt`
all fail (unknown identifier/constant, exit 1). Adding
`Mathlib.Analysis.SpecialFunctions.Pow.Real` makes every name above
resolve in the same probe. An adopting project module should import
`Pow.Real` explicitly rather than rely on transitivity (§6).

## 5. Assessment: `AbcAtTenth` vs full `AbcConjecture` as the hypothesis

**Recommendation: formalize the main theorem's hypothesis as `AbcPow10`
(unchanged from Phase 19), add `AbcConjecture` + the §2 bridge theorems
for fidelity. Do not hypothesize `AbcAtTenth` (or full `AbcConjecture`)
in the main theorem.**

| Candidate hypothesis | Consumer friction | Strength of conditional theorem | Verdict |
|---|---|---|---|
| `AbcPow10` (`ℕ`, `c^10 ≤ C₀·rad^11`) | None at use site — already consumed by `omegaFour_pos_eventually_of_abcPow10` (`Phase19ABC.lean:102`) | Strongest: assumes only the `ε=1/10` instance, in the weakest (integer) form | **Keep as main hypothesis** |
| `AbcAtTenth` (`ℝ`-`rpow`, `ε=1/10` only) | Every use site pays `rpow` friction; but the bridge to `AbcPow10` is the *same* core lemma | Weaker result (strictly stronger assumption in form, though equivalent at `ε=1/10` over `ℝ≥0`) | Optional named intermediate only |
| `AbcConjecture` (full `∀ε`) | Same friction, plus specialization step at each use | Weakest result (assumes all `ε`) | Fidelity def + bridge source only |

Reasoning: the §2 factorization shows `AbcAtTenth` buys nothing
mechanically. All `rpow` work lives in `abcPow10_of_forall_rpow`, whose
hypothesis is exactly the unfolded `AbcAtTenth` body with `C` as a
parameter — no new `def` is needed for the proof. `AbcAtTenth`'s only
value is documentary: a name for "abc at `ε = 1/10` in `rpow` form" that
a reader can compare against the textbook statement. That is worth its
4 lines **if** the lead wants the fidelity chain
`AbcConjecture ⇒ AbcAtTenth ⇒ AbcPow10` exhibited step by step (as in
§2); it is not worth making it a hypothesis anywhere. If definition
proliferation is a concern, drop `AbcAtTenth` and keep
`abcPow10_of_forall_rpow` + a one-line specialization corollary
`abcPow10_of_abcConjecture` proved by `obtain ⟨C, hC⟩ := h (1/10) …`
followed by `exact abcPow10_of_forall_rpow hC` (with the `hexp` rewrite)
— same code minus the def.

## 6. Integration into `Phase19ABC.lean` (for the lead; not done here)

1. **Do not paste the `AbcPow10` def** — it already exists at
   `Phase19ABC.lean:40-43` (same statement; `open UniqueFactorizationMonoid`
   makes its unqualified `radical` the same constant as §2's fully
   qualified form). Paste only: `AbcConjecture`, (optionally)
   `AbcAtTenth`, and the five theorems. No name collisions:
   project-wide grep for `abcPow10_of|AbcAtTenth|rpow_eleven|AbcConjecture`
   in `ProofGen/` returned no matches (§7).
2. **Imports:** convert §2's standalone `import`s to the project
   `module` style (`public import Mathlib.Analysis.SpecialFunctions.Pow.Real`
   alongside the existing lines 3–7). `Phase19ABC.lean`'s current imports
   (`WeakPNT`, `Primorial`, `Radical.NatInt`, `ExponentialBounds`) were
   *not* scratch-verified to expose `Real.rpow_mul_natCast`/`Nat.ceil`
   without the explicit `Pow.Real` import — §4's import probe showed
   these names are absent under `Radical.NatInt` alone, so add the line.
3. Keep fully qualified `UniqueFactorizationMonoid.radical` in the new
   defs/proofs (robust under the file's `open`, and identical constant).
4. After integration, the lead must run full `lake build` + `#print axioms
   abcPow10_of_abcConjecture` per AGENTS §3–4 before claiming the bridge
   in-project. Scratch exit 0 (§2) is evidence, not sign-off.

## 7. Verification log (this session)

All runs: PowerShell, `$OutputEncoding` = UTF-8-no-BOM,
`… | lake env lean --stdin`. No repo files written by these runs
(only this report).

- **Probe 1 (insufficient imports, discarded as evidence about names):**
  `import Mathlib.RingTheory.Radical.NatInt` only; `#check`
  `@Real.rpow_natCast/@Real.rpow_mul/@Real.rpow_le_rpow/@Real.rpow_nonneg`,
  `@pow_le_pow_left₀`, `@exists_nat_gt`, `@Nat.radical_pos`, `@Nat.ceil`,
  `@Nat.le_ceil`, `@Real.rpow_nat_inv_pow_nat`, `@mul_pow` → exit 1;
  only `pow_le_pow_left₀`, `Nat.radical_pos`, `mul_pow` resolved.
  (`Nat.radical_pos : ∀ (n : ℕ), 0 < radical n` — §3.3.)
- **Probe 2 (correct imports):** `import Mathlib.Analysis.SpecialFunctions.Pow.Real`
  (+ `Radical.NatInt`); `#check` of `Real.rpow_natCast`, `Real.rpow_mul`,
  `Real.rpow_mul_natCast`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`,
  `pow_le_pow_left₀`, `exists_nat_gt`, `Nat.radical_pos`, `Nat.ceil`,
  `Nat.le_ceil`, `Nat.ceil_pos`, `Na
...[truncated 4054 chars]