module

public import ProofGen.Erdos479.Phase229WeakKummer
public import ProofGen.Erdos479.Phase225SignedAssembly
public import ProofGen.Erdos479.Phase228Discover3

/-!
# Erdős Problem 479: Phase 230 — weakening the `a = 4` conjunct of `MixedWeak229`

## Correction to the sketched weighted form (read first)

The task sketch suggested the master needs the `(2ℓ)⁻¹`-weighted sum
`∑_ℓ (2ℓ)⁻¹‖N₁ − N/ℓ‖`.  Reading the actual chain refutes that shape:

* `KummerSignedRemainder220` (Phase 220/221SC) is the **unweighted** sum
  `∑_ℓ fourSignedPiece221SC X ℓ k ≤ C·X/(log X)²`
  (`FourSignedRemainder221SC`, Phase 221 `SignedCollapse:624`), and
  `fourSignedPiece221SC X ℓ k = |N₁ − N/ℓ|` at prime `ℓ ≥ 3`
  (`fourSignedPiece221SC_eq_abs`).
* Phase 225's `FourSignedRemainder221SC_of_fourPart225` reaches it by
  Cauchy–Schwarz in `j` per level (`fourSignedPiece ≤ √(chiRepFour225)`,
  `fourSignedPiece_le_sqrt_chiRep225`) and then Cauchy–Schwarz in `ℓ`
  **without weights** (`sum_sqrt_le_sqrt_card_mul221`):
  `∑_ℓ √chiRep_ℓ ≤ √(card · ∑_ℓ chiRep_ℓ)`, with
  `card ≤ 2√X·log X` (`card_levelRange169_le`) supplying the `√X·log X`
  factor that the dyadic arithmetic (`dyadic_arith221`) absorbs against
  `∑chiRep ≤ C·X√X/(log X)⁶`.

So the exact `a = 4` input the master consumes is the unweighted piece
sum (`ExactFour230` below, definitionally `FourSignedRemainder221SC`),
not a weighted one.  A `(2ℓ)⁻¹`-weighted bound is *weaker in the wrong
direction* (weights `≤ 1/6` at `ℓ ≥ 3` shrink the sum) and has no proved
edge to the master; §4 records what the weighted Cauchy–Schwarz does
prove (Tier B) and why it does not close the master (Tier C).

## The genuine weakening (Tier A)

Between `FourRepChiSq225` (`∑chiRep ≤ C·X√X/(log X)⁶`) and the exact
piece there is a strict intermediate, the summed square-root form:

```
WeakFour230 k : ∑_ℓ √(chiRepFour225 X ℓ k) ≤ C·X/(log X)²   eventually
```

proved here:

* `WeakFour230 → FourSignedRemainder221SC` (per level
  `fourSignedPiece ≤ √chiRep`);
* `FourChiSqLogFive230 → WeakFour230`, where the hypothesis is the
  summed bound at the **one-log weaker** scale
  `∑chiRep ≤ C·X√X/(log X)⁵` — unweighted CS in `ℓ` gives
  `√(card·∑chi) ≤ √(2√X·logX · CX√X/(logX)⁵) = √(2C)·X/(logX)²`;
* `FourRepChiSq225 → FourChiSqLogFive230` by monotonicity
  (`(log X)⁵ ≤ (log X)⁶` for `X ≥ 16`).

Hence with `MixedWeak230 k := WeakK229 k ∧ WeakFour230 k`
(`MixedWeak229` with its `a = 4` conjunct weakened) the master holds:
`KummerSignedRemainder220_of_mixedWeak230` (`k ≠ 0`), and
`MixedWeak229 → MixedWeak230`.  §5 proves the LogFive scale is not
`O` of the master scale (ratio `log X`), so the summed-χ² weakening is
strict as a scale scheme.

## Weighted CS and the `X²/(log X)⁴` illusion (Tier B)

With weights the CS in `ℓ` is much stronger, because
`∑_ℓ (2ℓ)⁻² = ¼∑ℓ⁻² ≤ 1/2` (`sum_inv_sq_levelRange222`):

```
(∑_ℓ (2ℓ)⁻¹√chiRep_ℓ)² ≤ (∑_ℓ (2ℓ)⁻²)(∑_ℓ chiRep_ℓ) ≤ ½∑chiRep_ℓ,
```

so `∑chiRep ≤ C·X²/(log X)⁴` implies the **weighted** piece bound at
`X/(log X)²` (`WeightedFour230_of_fourChiSqX2LogFour230`, via
`piece ≤ √chiRep`).  But `X²/(log X)⁴` exceeds the master scale by
`√X·(log X)²` (`xSq_div_logFour_gap230`, and
`xSq_logFour_not_O_master230`: it is not `O(X√X/(log X)⁶)`), and —
decisively — the weighted conclusion does not imply the unweighted
piece sum the master needs: at the top level `ℓ ≍ √X·log X` the weight
is `≍ (2√X·log X)⁻¹`, so a weighted bound loses exactly that factor
against the unweighted target (Tier C; no implication is claimed).

## Trivial bounds (Tier C, proved in tree)

The unconditional weighted bound is only `O(X)`:
`∑_ℓ (2ℓ)⁻¹·fourPiece ≤ X/2 + (3/2)·log X`
(`sum_weighted_fourSignedPiece_le225`, via `N_ℓ ≤ X/(2ℓ)+1`, the same
`∑N_ℓ ≤ 8·scale228` input `sum_apCardFour228_le228` in unweighted
form); its main term `X/2` is `((log X)²/2)` times the target
`X/(log X)²` (`four_weighted_gap225`) — two logs lost, not one.  The
unweighted trivial bound `(3/2)X·log X + 2√X·log X`
(`sum_fourSignedPiece_le225`) loses `(log X)³`.  Neither closes
`ExactFour230`; square-root cancellation at the summed scale above is
exactly what is missing.

## Tier summary

* Tier A (proved implications): `WeakFour230` named;
  `WeakFour230 → ExactFour230 = FourSignedRemainder221SC`;
  `FourChiSqLogFive230 → WeakFour230`;
  `FourRepChiSq225 → FourChiSqLogFive230 → WeakFour230`;
  `MixedWeak230 → KummerSignedRemainder220`, `MixedWeak229 → MixedWeak230`.
* Tier B (exact CS/scale arithmetic): weighted CS
  `∑(2ℓ)⁻¹√chiRep ≤ √(∑chiRep/2)`;
  `∑chiRep ≤ C·X²/(log X)⁴ ⇒ WeightedFour230`;
  scale identities/gaps and the two scale separations
  (`xSq_logFour_not_O_master230`, `logFive_not_O_master230`).
* Tier C (analysis): the weighted bound has no proved edge to the
  master (weight direction + top-level factor `2√X·log X`); trivial
  bounds miss by `(log X)²` (weighted) / `(log X)³` (unweighted).
* Open/named: `WeakFour230`, `FourChiSqLogFive230`, `WeightedFour230`,
  `FourChiSqX2LogFour230`, `MixedWeak230`, and Erdős 479.  No
  infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology ComplexConjugate

/-! ## 1. The exact readout: piece = `|N₁ − N/ℓ| ≤ √chiRep` -/

/-- **The signed split deviation is bounded by `√chiRep` in abs form
(Phase 230 wrapper):** `|N₁ − N/ℓ| ≤ √(chiRepFour225 X ℓ k)` at prime
`ℓ ≥ 3`, `k ≠ 0`.  This is `fourSignedPiece221SC_eq_abs` composed with
`fourSignedPiece_le_sqrt_chiRep225` (Phase 225, Cauchy–Schwarz in `j`);
it is also the square-root form of Phase 228 Discover3's
`sq_splitDev_le_chiRep228` (one of the five faces of `chiRepFour225`). -/
theorem abs_splitDev_le_sqrt_chiRep230 {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    |(((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| ≤
      Real.sqrt (chiRepFour225 X ℓ k) := by
  rw [← fourSignedPiece221SC_eq_abs hℓp h3 hk X]
  exact fourSignedPiece_le_sqrt_chiRep225 hℓp X

/-! ## 2. `WeakFour230`: the summed square-root weakening, and the exact piece -/

/-- **Summed square-root `a = 4` bound (Phase 230; open/named):**
`∑_ℓ √(chiRepFour225 X ℓ k) ≤ C·X/(log X)²` eventually over
`levelRange169 X`.  Strictly between `FourRepChiSq225` (which implies
it by CS in `ℓ` + the level count, §3) and the exact piece sum
`ExactFour230` (which it implies per level, below). -/
def WeakFour230 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, Real.sqrt (chiRepFour225 X ℓ k)) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Exact `a = 4` piece at the target scale (Phase 230; open/named):**
the unweighted sum `∑_ℓ fourSignedPiece221SC = ∑_ℓ |N₁ − N/ℓ|` is
`O(X/(log X)²)`.  This — not any `(2ℓ)⁻¹`-weighted sum — is the exact
input `KummerSignedRemainder220` consumes from the `a = 4` side. -/
def ExactFour230 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, fourSignedPiece221SC X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- `ExactFour230` is definitionally Phase 221SC's `a = 4` piece
remainder. -/
theorem exactFour230_iff230 {k : ℤ} :
    ExactFour230 k ↔ FourSignedRemainder221SC k := Iff.rfl

/-- **`WeakFour230 → ExactFour230` (Phase 230, Tier A):** per level
`fourSignedPiece ≤ √chiRep` (`fourSignedPiece_le_sqrt_chiRep225`,
Cauchy–Schwarz in `j`), summed verbatim.  Same constant. -/
theorem FourSignedRemainder221SC_of_weakFour230 {k : ℤ}
    (h : WeakFour230 k) : FourSignedRemainder221SC k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  refine le_trans ?_ (hb X hX)
  apply Finset.sum_le_sum
  intro ℓ hℓ
  obtain ⟨-, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
  exact fourSignedPiece_le_sqrt_chiRep225 hℓp X

/-- `WeakFour230 → ExactFour230` in the `ExactFour230` naming. -/
theorem ExactFour230_of_weakFour230 {k : ℤ} (h : WeakFour230 k) :
    ExactFour230 k :=
  exactFour230_iff230.mpr (FourSignedRemainder221SC_of_weakFour230 h)

/-! ## 3. One log weaker summed χ² suffices: the `log⁵` scale -/

/-- **Summed `a = 4` χ² at the `(log X)⁵` scale (Phase 230;
open/named):** `∑chiRepFour225 ≤ C·X√X/(log X)⁵` eventually — one log
power weaker than `FourRepChiSq225`.  By unweighted CS in `ℓ` with
`card ≤ 2√X·log X` this already gives `WeakFour230` (next theorem);
Phase 225's dyadic arithmetic had a full `(log X)` of slack
(`card·sum ≤ 2C·X²/(log X)⁵ ≤ 2C·X²/(log X)⁴` there). -/
def FourChiSqLogFive230 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **`FourChiSqLogFive230 → WeakFour230` (Phase 230, Tier A):**
`∑√chiRep ≤ √(card·∑chiRep)` (`sum_sqrt_le_sqrt_card_mul221`),
`card ≤ 2√X·log X`, and
`(2√X·logX)·(CX√X/(logX)⁵) = 2C·X²/(logX)⁴`.  Constant `√(2C)`. -/
theorem WeakFour230_of_fourChiSqLogFive230 {k : ℤ}
    (h : FourChiSqLogFive230 k) : WeakFour230 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨Real.sqrt (2 * C), Real.sqrt_pos.mpr (by linarith), max X₀ 16,
    fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hLne : Real.log (X : ℝ) ≠ 0 := hLpos.ne'
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
    card_levelRange169_le X hX16
  have hsX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hsum := hb X hX₀
  have hsumnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k :=
    Finset.sum_nonneg fun ℓ _ => chiRepFour225_nonneg _ _ _
  have heq1 : (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
        (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) =
      2 * C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
    calc (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
            (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5)
        = 2 * C * (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
            Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by ring
      _ = 2 * C * (X : ℝ) * (X : ℝ) * Real.log (X : ℝ) /
            (Real.log (X : ℝ)) ^ 5 := by rw [hsX]
      _ = 2 * C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
          rw [show (Real.log (X : ℝ)) ^ 5 =
              (Real.log (X : ℝ)) ^ 4 * Real.log (X : ℝ) by ring,
            show 2 * C * (X : ℝ) * (X : ℝ) * Real.log (X : ℝ) =
              (2 * C * (X : ℝ) ^ 2) * Real.log (X : ℝ) by ring]
          exact mul_div_mul_right _ _ hLne
  have hsqrt_eq : Real.sqrt (2 * C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) =
      Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hlog4 : (Real.log (X : ℝ)) ^ 4 = ((Real.log (X : ℝ)) ^ 2) ^ 2 := by
      ring
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (Nat.cast_nonneg X), hlog4,
      Real.sqrt_sq (by positivity)]
  calc (∑ ℓ ∈ levelRange169 X, Real.sqrt (chiRepFour225 X ℓ k))
      ≤ Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) :=
        sum_sqrt_le_sqrt_card_mul221 fun ℓ _ => chiRepFour225_nonneg _ _ _
    _ ≤ Real.sqrt ((2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
          (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5)) :=
        Real.sqrt_le_sqrt (mul_le_mul hcard hsum hsumnn (by positivity))
    _ = Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        rw [heq1, hsqrt_eq]

/-- **`FourRepChiSq225 → FourChiSqLogFive230` (Phase 230, Tier A):**
monotonicity in the log power (`(log X)⁵ ≤ (log X)⁶` for `X ≥ 16`),
same constant. -/
theorem FourChiSqLogFive230_of_fourRepChiSq225 {k : ℤ}
    (h : FourRepChiSq225 k) : FourChiSqLogFive230 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  refine le_trans (hb X hX₀) ?_
  have hnum : (0 : ℝ) ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) := by positivity
  have hpow : (Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ 6 :=
    pow_le_pow_right₀ hlog1 (by norm_num)
  exact div_le_div_of_nonneg_left hnum (pow_pos (by linarith) 5) hpow

/-- **`FourRepChiSq225 → WeakFour230` (Phase 230, Tier A):** the
one-direction weakening of the `a = 4` conjunct of `MixedWeak229`,
through the `(log X)⁵` scale. -/
theorem WeakFour230_of_fourRepChiSq225 {k : ℤ}
    (h : FourRepChiSq225 k) : WeakFour230 k :=
  WeakFour230_of_fourChiSqLogFive230 (FourChiSqLogFive230_of_fourRepChiSq225 h)

/-! ## 4. The mixed input with the weakened `a = 4` conjunct, and the master -/

/-- **Mixed weak input with weakened `a = 4` conjunct (Phase 230;
open/named):** `WeakK229` at the weak scale and `WeakFour230` (summed
square roots) for `a = 4`, replacing `FourRepChiSq225` in
`MixedWeak229`. -/
def MixedWeak230 (k : ℤ) : Prop :=
  WeakK229 k ∧ WeakFour230 k

/-- `MixedWeak229 → MixedWeak230` (Phase 230): the `a = k` conjunct by
projection, the `a = 4` conjunct by `WeakFour230_of_fourRepChiSq225`. -/
theorem mixedWeak230_of_mixedWeak229 {k : ℤ} (h : MixedWeak229 k) :
    MixedWeak230 k :=
  ⟨h.1, WeakFour230_of_fourRepChiSq225 h.2⟩

/-- **Master from the weakened mixed input (Phase 230, Tier A as an
implication):** `MixedWeak230 k → KummerSignedRemainder220 k`
(`k ≠ 0`), through the split pieces: `WeakK229 → KChiSqOnly225 →
KSignedRemainder221SC` (Phase 229 + Phase 225) and
`WeakFour230 → FourSignedRemainder221SC` (§2), recombined by
`KummerSignedRemainder221SC_iff_split`/`_iff220`. -/
theorem KummerSignedRemainder220_of_mixedWeak230 {k : ℤ} (hk : k ≠ 0)
    (h : MixedWeak230 k) : KummerSignedRemainder220 k :=
  (KummerSignedRemainder221SC_iff220 hk).mp
    (KummerSignedRemainder221SC_iff_split.mpr
      ⟨FourSignedRemainder221SC_of_weakFour230 h.2,
        KSignedRemainder221SC_of_KChiSqOnly225 hk
          (KChiSqOnly225_of_weakK229 hk h.1)⟩)

/-- **Master form (Phase 230):** alias of
`KummerSignedRemainder220_of_mixedWeak230` in the `master_of_*`
convention. -/
theorem master_of_mixedWeak230 {k : ℤ} (hk : k ≠ 0) (h : MixedWeak230 k) :
    KummerSignedRemainder220 k :=
  KummerSignedRemainder220_of_mixedWeak230 hk h

/-- `MixedWeak229 → KummerSignedRemainder220` through `MixedWeak230`
(Phase 230; the same conclusion as Phase 229's
`KummerSignedRemainder220_of_mixedWeak229`, now factoring through the
weakened `a = 4` conjunct). -/
theorem KummerSignedRemainder220_of_mixedWeak229_via230 {k : ℤ} (hk : k ≠ 0)
    (h : MixedWeak229 k) : KummerSignedRemainder220 k :=
  KummerSignedRemainder220_of_mixedWeak230 hk (mixedWeak230_of_mixedWeak229 h)

/-! ## 5. Weighted Cauchy–Schwarz (Tier B): what `(2ℓ)⁻¹` weights buy, and what they do not -/

/-- **Weighted `a = 4` piece bound (Phase 230; open/named):** the
`(2ℓ)⁻¹`-weighted piece sum is `O(X/(log X)²)`.  Recorded for the
Tier-B analysis only: unlike `ExactFour230` it has **no proved edge
to the master** (§6, Tier C), because the master consumes the
unweighted piece sum. -/
def WeightedFour230 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
        (2 * (ℓ : ℝ))⁻¹ * fourSignedPiece221SC X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Summed `a = 4` χ² at the `X²/(log X)⁴` scale (Phase 230;
open/named):** far weaker than `FourRepChiSq225` (it exceeds that
scale by `√X·(log X)²`, §6).  It suffices for the *weighted* bound
below, not for `WeakFour230`. -/
def FourChiSqX2LogFour230 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4

/-- **Weighted CS in `ℓ` (Phase 230, Tier B):**
`∑_ℓ (2ℓ)⁻¹√chiRep_ℓ ≤ √(∑_ℓ chiRep_ℓ / 2)`, from
`Finset.sum_mul_sq_le_sq_mul_sq` with `a_ℓ = (2ℓ)⁻¹`,
`b_ℓ = √chiRep_ℓ`, and `∑_ℓ (2ℓ)⁻² = ¼∑ℓ⁻² ≤ 1/2`
(`sum_inv_sq_levelRange222`).  No level-count factor appears — this
is exactly why the weighted conclusion below is available at the
`X²/(log X)⁴` χ² scale, unlike the unweighted `WeakFour230`. -/
theorem sum_weighted_sqrt_chiRep_le230 {X : ℕ} (hX16 : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X,
        (2 * (ℓ : ℝ))⁻¹ * Real.sqrt (chiRepFour225 X ℓ k)) ≤
      Real.sqrt ((∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) / 2) := by
  have ha2 : (∑ ℓ ∈ levelRange169 X, ((2 * (ℓ : ℝ))⁻¹) ^ 2) ≤ 1 / 2 := by
    calc (∑ ℓ ∈ levelRange169 X, ((2 * (ℓ : ℝ))⁻¹) ^ 2)
        = ∑ ℓ ∈ levelRange169 X, (1 / 4) * ((ℓ : ℝ)⁻¹) ^ 2 := by
          apply Finset.sum_congr rfl
          intro ℓ _
          rw [mul_inv]
          ring
      _ = (1 / 4) * (∑ ℓ ∈ levelRange169 X, ((ℓ : ℝ)⁻¹) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 4) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_levelRange222 hX16)
            (by norm_num)
      _ = 1 / 2 := by norm_num
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (levelRange169 X)
    (fun ℓ => (2 * (ℓ : ℝ))⁻¹) (fun ℓ => Real.sqrt (chiRepFour225 X ℓ k))
  have hsqb : (∑ ℓ ∈ levelRange169 X,
        (Real.sqrt (chiRepFour225 X ℓ k)) ^ 2) =
      ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k :=
    Finset.sum_congr rfl fun ℓ _ =>
      Real.sq_sqrt (chiRepFour225_nonneg _ _ _)
  rw [hsqb] at hcs
  have hchinn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k :=
    Finset.sum_nonneg fun ℓ _ => chiRepFour225_nonneg _ _ _
  have hprod : (∑ ℓ ∈ levelRange169 X,
        (2 * (ℓ : ℝ))⁻¹ * Real.sqrt (chiRepFour225 X ℓ k)) ^ 2 ≤
      (1 / 2) * (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) :=
    le_trans hcs (mul_le_mul_of_nonneg_right ha2 hchinn)
  have hnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
      (2 * (ℓ : ℝ))⁻¹ * Real.sqrt (chiRepFour225 X ℓ k) :=
    Finset.sum_nonneg fun ℓ _ =>
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  calc (∑ ℓ ∈ levelRange169 X,
          (2 * (ℓ : ℝ))⁻¹ * Real.sqrt (chiRepFour225 X ℓ k))
      = Real.sqrt ((∑ ℓ ∈ levelRange169 X,
          (2 * (ℓ : ℝ))⁻¹ * Real.sqrt (chiRepFour225 X ℓ k)) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((1 / 2) *
          (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k)) :=
        Real.sqrt_le_sqrt hprod
    _ = Real.sqrt ((∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) / 2) := by
        congr 1
        ring

/-- **`∑chiRep ≤ C·X²/(log X)⁴ ⇒ WeightedFour230` (Phase 230,
Tier B):** per level `piece ≤ √chiRep`, then the weighted CS above;
`√((CX²/(logX)⁴)/2) = √(C/2)·X/(log X)²`.  This does **not** give
`WeakFour230` or the master: the conclusion is weighted (§6). -/
theorem WeightedFour230_of_fourChiSqX2LogFour230 {k : ℤ}
    (h : FourChiSqX2LogFour230 k) : WeightedFour230 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨Real.sqrt (C / 2), Real.sqrt_pos.mpr (by linarith), max X₀ 16,
    fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hsqrt_eq : Real.sqrt ((C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) / 2) =
      Real.sqrt (C / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hlog4 : (Real.log (X : ℝ)) ^ 4 = ((Real.log (X : ℝ)) ^ 2) ^ 2 := by
      ring
    have heq : (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) / 2 =
        (C / 2) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) := by ring
    rw [heq, Real.sqrt_mul (by linarith),
      Real.sqrt_div (x := (X : ℝ) ^ 2) (by positivity),
      Real.sqrt_sq (Nat.cast_nonneg X), hlog4,
      Real.sqrt_sq (by positivity)]
    ring
  calc (∑ ℓ ∈ levelRange169 X,
          (2 * (ℓ : ℝ))⁻¹ * fourSignedPiece221SC X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X,
          (2 * (ℓ : ℝ))⁻¹ * Real.sqrt (chiRepFour225 X ℓ k) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨-, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact mul_le_mul_of_nonneg_left
          (fourSignedPiece_le_sqrt_chiRep225 hℓp X) (by positivity)
    _ ≤ Real.sqrt ((∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) / 2) :=
        sum_weighted_sqrt_chiRep_le230 hX16 k
    _ ≤ Real.sqrt ((C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) / 2) :=
        Real.sqrt_le_sqrt (by linarith [hb X hX₀])
    _ = Real.sqrt (C / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hsqrt_eq

/-- **`WeakFour230 → WeightedFour230` (Phase 230):** the weights are
`≤ 1` (`(2ℓ)⁻¹ ≤ 1` for `ℓ ≥ 1`) and the piece is nonnegative.
One direction only: the weighted bound is strictly weaker as a
scheme (§6) and is not used for the master. -/
theorem WeightedFour230_of_weakFour230 {k : ℤ} (h : WeakFour230 k) :
    WeightedFour230 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  calc (∑ ℓ ∈ levelRange169 X,
          (2 * (ℓ : ℝ))⁻¹ * fourSignedPiece221SC X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X, fourSignedPiece221SC X ℓ k := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, -, -⟩ := mem_levelRange169.mp hℓ
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
        have hfac : (2 * (ℓ : ℝ))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith)
        have hnn : (0 : ℝ) ≤ fourSignedPiece221SC X ℓ k := by
          unfold fourSignedPiece221SC
          exact norm_nonneg _
        exact mul_le_of_le_one_left hnn hfac
    _ ≤ ∑ ℓ ∈ levelRange169 X, Real.sqrt (chiRepFour225 X ℓ k) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨-, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact fourSignedPiece_le_sqrt_chiRep225 hℓp X
    _ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hb X hX

/-- **Unconditional weighted trivial bound (Phase 230 wrapper of
Phase 225):** `∑_ℓ (2ℓ)⁻¹·fourPiece ≤ X/2 + (3/2)·log X` for
`X ≥ 16` (`sum_weighted_fourSignedPiece_le225`, via
`N_ℓ ≤ X/(2ℓ) + 1`).  This is `O(X)`, not `O(X/(log X)²)`: the gap
is two log powers (`four_weighted_gap225`: `X/2` is
`((log X)²/2)·X/(log X)²`). -/
theorem sum_weighted_fourSignedPiece_le230 {k : ℤ} (hk : k ≠ 0) {X : ℕ}
    (hX16 : 16 ≤ X) :
    (∑ ℓ ∈ levelRange169 X,
        (2 * (ℓ : ℝ))⁻¹ * fourSignedPiece221SC X ℓ k) ≤
      (X : ℝ) / 2 + (3 / 2) * Real.log (X : ℝ) :=
  sum_weighted_fourSignedPiece_le225 hk hX16

/-! ## 6. Scale identities and separations (Tier B), and the weighted obstruction (Tier C) -/

/-- **Gap identity for the `X²/(log X)⁴` scale (Phase 230):**
`X²/(log X)⁴ = (√X·(log X)²)·(X√X/(log X)⁶)`.  The `X²/(log X)⁴`
χ² scale of §5 exceeds the master scale by `√X·(log X)²`. -/
theorem xSq_div_logFour_gap230 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 =
      (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
  have hs : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have e1 : (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) =
      (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
        (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ 6 := by ring
  rw [e1, hs]
  field_simp

/-- **The `(log X)⁵` scale is `(log X)` times the master scale
(Phase 230):** `X√X/(log X)⁵ = (log X)·(X√X/(log X)⁶)`. -/
theorem logFive_eq_mul_master230 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 =
      Real.log (X : ℝ) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
  field_simp

/-- **Scale separation for `X²/(log X)⁴` (Phase 230):** it is not
`O(X√X/(log X)⁶)` (ratio `√X·(log X)² → ∞`; from
`(log X)² ≤ √X/(C+1)` eventually, `eventually_log_pow_le_sqrt172` at
`n = 2`).  Hence the `X²/(log X)⁴` χ² hypothesis of §5 does not
imply `FourRepChiSq225` as a scale scheme, and the weighted route
cannot be upgraded to the master scale this way. -/
theorem xSq_logFour_not_O_master230 :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨X₂, hX₂⟩ := eventually_log_pow_le_sqrt172 (n := 2) (by norm_num)
    (ε' := 1 / (C + 1)) (by positivity)
  set X : ℕ := max (max X₀ X₂) 16 with hXdef
  have hX₀ : X₀ ≤ X := le_trans (le_max_left X₀ X₂) (le_max_left _ _)
  have hX₂X : X₂ ≤ X := le_trans (le_max_right X₀ X₂) (le_max_left _ _)
  have hX16 : 16 ≤ X := le_max_right _ _
  obtain ⟨hlog1, hpow⟩ := hX₂ X hX₂X
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hSpos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
  have hC1pos : (0 : ℝ) < C + 1 := by linarith
  have h2mul : (C + 1) * (Real.log (X : ℝ)) ^ 2 ≤ Real.sqrt (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpow hC1pos.le
    have heq : (C + 1) * (1 / (C + 1) * Real.sqrt (X : ℝ)) =
        Real.sqrt (X : ℝ) := by
      field_simp
    rwa [heq] at hmul
  have hbX := hb X hX₀
  have hmul := mul_le_mul_of_nonneg_right hbX (pow_nonneg hLpos.le 6)
  have e1 : ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) *
        (Real.log (X : ℝ)) ^ 6 =
      (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
    field_simp
  have e2 : (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) *
        (Real.log (X : ℝ)) ^ 6 =
      C * (X : ℝ) * Real.sqrt (X : ℝ) := by
    field_simp
  rw [e1, e2] at hmul
  have hs : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hle : Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ C := by
    have h3 : (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) *
          ((X : ℝ) * Real.sqrt (X : ℝ)) ≤
        C * ((X : ℝ) * Real.sqrt (X : ℝ)) := by
      calc (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) *
              ((X : ℝ) * Real.sqrt (X : ℝ))
          = (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
              (Real.log (X : ℝ)) ^ 2 := by ring
        _ = (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by rw [hs]; ring
        _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) := hmul
        _ = C * ((X : ℝ) * Real.sqrt (X : ℝ)) := by ring
    exact le_of_mul_le_mul_right h3 (mul_pos hXpos hSpos)
  have hL4 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog1 4
    simpa using h
  have hstep2 : ((C + 1) * (Real.log (X : ℝ)) ^ 2) * (Real.log (X : ℝ)) ^ 2 ≤
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right h2mul (pow_nonneg hLpos.le 2)
  have heq4 : ((C + 1) * (Real.log (X : ℝ)) ^ 2) * (Real.log (X : ℝ)) ^ 2 =
      (C + 1) * (Real.log (X : ℝ)) ^ 4 := by ring
  rw [heq4] at hstep2
  have hC1le : C + 1 ≤ (C + 1) * (Real.log (X : ℝ)) ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hL4 hC1pos.le
    simpa using h
  linarith [hle, hstep2, hC1le]

/-- **Scale separation for the `(log X)⁵` scale (Phase 230):**
`X√X/(log X)⁵` is not `O(X√X/(log X)⁶)` (ratio `log X → ∞`; take
`X` with `log X > C+1` via `exp (C+1) < X`).  Hence
`FourChiSqLogFive230` is strictly weaker than `FourRepChiSq225` as
a scale scheme, while still implying `WeakFour230` (§3) and so the
master through `MixedWeak230`. -/
theorem logFive_not_O_master230 :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (C + 1))
  set X : ℕ := max (max X₀ N) 16 with hXdef
  have hX₀ : X₀ ≤ X := le_trans (le_max_left X₀ N) (le_max_left _ _)
  have hXN : N ≤ X := le_trans (le_max_right X₀ N) (le_max_left _ _)
  have hX16 : 16 ≤ X := le_max_right _ _
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hSpos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
  have hXgt : Real.exp (C + 1) < (X : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hXN)
  have hLgt : C + 1 < Real.log (X : ℝ) :=
    (Real.lt_log_iff_exp_lt hXpos).mpr hXgt
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hbX := hb X hX₀
  have hmul := mul_le_mul_of_nonneg_right hbX (pow_nonneg hLpos.le 6)
  have e1 : ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) *
        (Real.log (X : ℝ)) ^ 6 =
      (X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    field_simp
  have e2 : (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) *
        (Real.log (X : ℝ)) ^ 6 =
      C * (X : ℝ) * Real.sqrt (X : ℝ) := by
    field_simp
  rw [e1, e2] at hmul
  have hle : Real.log (X : ℝ) ≤ C := by
    have h3 : ((X : ℝ) * Real.sqrt (X : ℝ)) * Real.log (X : ℝ) ≤
        ((X : ℝ) * Real.sqrt (X : ℝ)) * C := by
      calc ((X : ℝ) * Real.sqrt (X : ℝ)) * Real.log (X : ℝ)
          = (X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring
        _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) := hmul
        _ = ((X : ℝ) * Real.sqrt (X : ℝ)) * C := by ring
    exact le_of_mul_le_mul_left h3 (mul_pos hXpos hSpos)
  linarith [hLgt, hle]

end ProofGen.Erdos479
