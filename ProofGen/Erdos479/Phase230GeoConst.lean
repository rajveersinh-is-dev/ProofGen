module

public import ProofGen.Erdos479.Phase229Geo

/-!
# Erdős Problem 479: Phase 230 — The sharp geometric constant (Tier A)

## Answer in one paragraph

Phase 229 (`Phase229Geo.lean`, header §(B)) proved the constant-form
geometric upgrade at the threshold `c < δ/4`, where the FinPass margin
is `(δ/2)·π(X) ≤ finPass` and the signed remainder is `≤ c·X/log X`
along `X = Y·R^j`: the factor `2` was exactly the slack in the crude
bound `π(X) ≥ X/(2 log X)` (its `primeCounting_bounds_eventually`).
This file sharpens that conversion to the factor `1+o(1)` already
available from the prime number theorem
(`Nat.isEquivalent_primeCounting`, used in Phase 39/45): for every
`a > 1`, eventually `X/log X ≤ a·π(X)` (`X_div_log_le_mul_primeCounting230`),
and no factor `a < 1` works eventually
(`no_eventual_X_div_log_le_factor_lt_one230`), so `1` is the exact
infimum of conversion factors.  In π-units the sharp statement is:

```
sectorDev230 k (Y·R^j) ≤ c·π(Y·R^j),   c < δ/2   ⟹   DensityHypFour k
```

(`density_of_geoConst230`), i.e. with `μ := δ/2` the actual FinPass
margin, `c < μ`: the deviation budget is the margin itself.  In
`X/log X`-units for the signed remainder the same threshold
`c < δ/2` holds (`density_of_geoConstSharp230`), doubling Phase 229's
`δ/4`.  Everything is conditional on the named inputs (FinPass margin
resp. `SectorSplitHypFour`, `APDevSmallHyp172`, signed-equidistribution,
`PPowHyp219`); Erdős 479 is open.

## (B) Where `δ/2` comes from, and in what sense it is sharp

The sector budget (Phase 41 `finPass_card_le`, Phase 229 header table)
subtracts four terms from the margin `(δ/2)·π(X)`, in units of `π(X)`:

| term | bound | can be made |
|---|---|---|
| main tail `(5/2)(X/logX)·Σℓ⁻²`, `ℓ>y₀` | `≤ 5/y₀ · π(X)` | `η·π(X)`, any `η>0` |
| exception count `CE·#levels` | `o(π(X))` (log-cube) | `η·π(X)`, any `η>0` |
| corrected deviation | `≤ c·π(X)` | **fixed** `c` (π-form) |
| large tail | `o(π(X))` unconditionally | `η·π(X)`, any `η>0` |

Three `η`'s are absorbable, so a positive residual exists iff
`δ/2 − c − 3η > 0` for some `η > 0`, i.e. iff **`c < δ/2`**
(`exists_eta_residual_pos_iff230`, proved below; the sector proof
uses `η = (δ/2−c)/4`, leaving residual `(δ/2−c)/4`).  That is the
exact threshold of this budget, in π-units.

For the `X/log X` form, `X/log X ~ π(X)` (PNT), so the conversion
factor between the two unit systems has infimum `1`: every `a > 1`
works eventually and no `a < 1` does (both proved below).  Hence
`c < δ/2` in `X/log X`-units is also the exact threshold *of this
route*: a constant `c ≥ δ/2` would, after conversion at any factor
`a > 1`, still exceed the margin `δ/2`.  Phase 229's `δ/4` was the
same computation with the crude factor `2` in place of `1+o(1)`.

Honesty clause (as in Phase 229): this sharpness is route-sharpness
of the budget `margin − deviation − 3η`.  It does **not** claim that
`c ≥ δ/2` refutes anything about the actual signed sums or about
`DensityHypFour` — a different proof with a larger effective margin
or a sharper sector decomposition is not excluded.  No arithmetic
necessity is claimed.

Remark on `density228_of_sectorGeo228`: there the sector density
`d` (called `δ` in Phase 228) enters with a loss `d/(4R)` across one
geometric block, but `DensityHypFour` accepts any positive constant,
so that loss has no threshold impact; the binding threshold is the
FinPass margin `δ/2` above, not the block factor `4R`.

## Strictness (Tier B)

* The three-half scale `X/(log X·√(log X))` is `o(X/log X)`
  (`scale_X_div_log_three_half228_littleO`, Phase 228) but not
  `O(X/(log X)²)` (`scale_X_div_log_three_half228_not_old`, Phase 228):
  the geometric little-o form is strictly weaker than the old
  pointwise `O(X/(logX)²)` form as a scale scheme
  (`scale_three_half_separates230`).
* A constant scale `c·X/log X` (`c>0`) is not `O(X/(logX)²)`
  (`scale_const_mul_X_div_log_not_old230`, new here — the ratio is
  `log X → ∞`) and not `o(X/log X)` (`scale_const_not_littleO229`,
  Phase 229): `const_scale_separates230`.  So the constant form is
  strictly weaker than both the old pointwise form and the
  little-o form as a scale, while (Tier A) still closing the sector
  budget at the single value dictated by the margin.

All new hypotheses are *definitions*; the theorems are implications
between named inputs.  No infinitude is proved unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## The sector deviation in π-units (Phase 230) -/

/-- **Sector (corrected pair) deviation at `X` (Phase 230):** the
summed absolute pair deviation over `levelRange169 X` — the corrected
sum of Phase 169/220/228/229, named here because the sharp threshold
is stated directly against it in π-units.  It is a sum of absolute
values, hence `≥ 0` (`sectorDev230_nonneg`), so `|sectorDev230| ≤ …`
and `sectorDev230 ≤ …` coincide. -/
noncomputable def sectorDev230 (k : ℤ) (X : ℕ) : ℝ :=
  ∑ ℓ ∈ levelRange169 X,
    (|(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
     |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)

/-- **Corrected sector deviation at a fixed constant, π-units,
geometric form (Phase 230):** `sectorDev230 k X ≤ c·π(X)` along a
geometric subsequence `X = Y·R^j`.  This is the input shape consumed
directly by `sectorGeo230_of_correctedPiConst230` at the sharp budget
`c < δ/2`; `CorrectedGeoConstAt229` is the same sum bounded by
`C·X/log X` instead. -/
def CorrectedGeoPiConstAt230 (k : ℤ) (c : ℝ) : Prop :=
  ∃ Y R j₀ : ℕ, 1 ≤ Y ∧ 2 ≤ R ∧ ∀ j ≥ j₀,
    sectorDev230 k (Y * R ^ j) ≤ c * (Nat.primeCounting (Y * R ^ j) : ℝ)

/-- **Bundled sharp small-constant geometric input (Phase 230;
named/open).**  As Phase 229's `KummerSignedRemainderGeoConst229`,
but with the sharpened threshold `c < δ/2` (in place of `δ/4`):
a sector margin `δ > 0` carrying the FinPass lower bound
`(δ/2)·π(X) ≤ finPass` at every large cutoff, and the signed
remainder `≤ c·X/log X` along a geometric subsequence.  Consumed by
`density_of_geoConstSharp230`. -/
def KummerSignedRemainderGeoConst230 (k : ℤ) : Prop :=
  ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ c < δ / 2 ∧
    (∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (δ / 2) * (Nat.primeCounting X : ℝ) ≤
        ((finPassFour k X y₁).card : ℝ)) ∧
    KummerSignedRemainderGeoConstAt229 k c

theorem sectorDev230_nonneg (k : ℤ) (X : ℕ) : 0 ≤ sectorDev230 k X :=
  Finset.sum_nonneg fun _ℓ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

/-! ## Sharp π conversion: factor `1+o(1)` (Phase 230, Tier A) -/

/-- **Sharp two-sided π bounds at every factor `a > 1` (Phase 230):**
eventually `(1/a)·(X/log X) ≤ π(X) ≤ a·(X/log X)`.  This is
`Nat.isEquivalent_primeCounting` (`π(X)/(X/log X) → 1`) run at
distance `1 − 1/a`, generalising Phase 39's
`primeCounting_bounds_eventually` (factor `2`); no new analytic input
beyond the PNT already used in the project. -/
theorem primeCounting_sharp_bounds230 {a : ℝ} (ha : 1 < a) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (1 / a) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (Nat.primeCounting X : ℝ) ∧
      (Nat.primeCounting X : ℝ) ≤ a * ((X : ℝ) / Real.log (X : ℝ)) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hδpos : (0 : ℝ) < 1 - 1 / a := by
    have heq : (1 : ℝ) - 1 / a = (a - 1) / a := by
      field_simp
    rw [heq]
    exact div_pos (by linarith) ha0
  have hle_a : (2 : ℝ) - 1 / a ≤ a := by
    have hsq : (0 : ℝ) ≤ (a - 1) ^ 2 := sq_nonneg _
    have h := (div_le_iff₀ ha0).mpr
      (show 2 * a - 1 ≤ a * a by nlinarith [hsq])
    have heq2 : (2 * a - 1) / a = 2 - 1 / a := by
      field_simp
    rwa [heq2] at h
  have heq := Nat.isEquivalent_primeCounting
  have hrat : Filter.Tendsto
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      Filter.atTop (nhds 1) := by
    have hne : ∀ᶠ x : ℝ in Filter.atTop, x / Real.log x ≠ 0 := by
      filter_upwards [Filter.eventually_gt_atTop 1] with x hx
      exact div_ne_zero (by linarith) (ne_of_gt (Real.log_pos hx))
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).1 heq
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      dist ((Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) 1 < 1 - 1 / a :=
    (Metric.tendsto_nhds.1 hrat) _ hδpos
  have hevN : ∀ᶠ X : ℕ in Filter.atTop,
      dist ((Nat.primeCounting X : ℝ) / ((X : ℝ) / Real.log X)) 1 < 1 - 1 / a := by
    have h := Filter.Tendsto.eventually tendsto_natCast_atTop_atTop hev
    simp only [Nat.floor_natCast] at h
    exact h
  obtain ⟨Xπ, hXπ⟩ := Filter.eventually_atTop.1 hevN
  refine ⟨max Xπ 3, fun X hX => ?_⟩
  have hdist := hXπ X (le_trans (le_max_left _ _) hX)
  have hX1 : (1 : ℝ) < (X : ℝ) := by
    exact_mod_cast (show 1 < X by omega)
  have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos hX1
  have hgpos : (0 : ℝ) < (X : ℝ) / Real.log (X : ℝ) :=
    div_pos (by linarith) hlogpos
  rw [Real.dist_eq] at hdist
  have hlo : (1 : ℝ) / a <
      (Nat.primeCounting X : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) := by
    have h1 := (abs_lt.1 hdist).1
    linarith
  have hhi : (Nat.primeCounting X : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) <
      2 - 1 / a := by
    have h2 := (abs_lt.1 hdist).2
    linarith
  have h1 : (1 / a) * ((X : ℝ) / Real.log (X : ℝ)) <
      (Nat.primeCounting X : ℝ) := (lt_div_iff₀ hgpos).1 hlo
  have h2 : (Nat.primeCounting X : ℝ) < (2 - 1 / a) * ((X : ℝ) / Real.log (X : ℝ)) :=
    (div_lt_iff₀ hgpos).1 hhi
  have h3 : (2 - 1 / a) * ((X : ℝ) / Real.log (X : ℝ)) ≤
      a * ((X : ℝ) / Real.log (X : ℝ)) :=
    mul_le_mul_of_nonneg_right hle_a hgpos.le
  exact ⟨h1.le, le_trans h2.le h3⟩

/-- **`X/log X ≤ a·π(X)` eventually, every `a > 1` (Phase 230):**
the conversion used to pass from `X/log X`-units to π-units at an
arbitrarily small loss.  Replaces Phase 229's `X/log X ≤ 2π(X)`. -/
theorem X_div_log_le_mul_primeCounting230 {a : ℝ} (ha : 1 < a) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) / Real.log (X : ℝ) ≤ a * (Nat.primeCounting X : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := primeCounting_sharp_bounds230 ha
  have ha0 : (0 : ℝ) < a := by linarith
  refine ⟨X₀, fun X hX => ?_⟩
  have h := (hX₀ X hX).1
  have heq : a * ((1 / a) * ((X : ℝ) / Real.log (X : ℝ))) =
      (X : ℝ) / Real.log (X : ℝ) := by
    field_simp
  calc (X : ℝ) / Real.log (X : ℝ)
      = a * ((1 / a) * ((X : ℝ) / Real.log (X : ℝ))) := heq.symm
    _ ≤ a * (Nat.primeCounting X : ℝ) :=
        mul_le_mul_of_nonneg_left h ha0.le

/-- **No conversion factor `< 1` (Phase 230, Tier B):** for `a < 1`
there is no eventual bound `X/log X ≤ a·π(X)`.  Together with
`X_div_log_le_mul_primeCounting230`, the conversion factor `1` is
the exact infimum — the analytic reason the `X/log X`-unit threshold
of this route is `δ/2` and not larger. -/
theorem no_eventual_X_div_log_le_factor_lt_one230 {a : ℝ} (ha : a < 1) :
    ¬ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) / Real.log (X : ℝ) ≤ a * (Nat.primeCounting X : ℝ) := by
  rintro ⟨X₀, hX₀⟩
  by_cases ha0 : 0 < a
  · obtain ⟨b, hb1, hba⟩ := exists_between (show (1 : ℝ) < 1 / a by
      rw [lt_div_iff₀ ha0]
      linarith)
    obtain ⟨X₁, hX₁⟩ := primeCounting_sharp_bounds230 hb1
    set X : ℕ := max (max X₀ X₁) 3 with hXdef
    have hX₀le : X₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
    have hX₁le : X₁ ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
    have hX3 : 3 ≤ X := le_max_right _ _
    have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have ht : (0 : ℝ) < (X : ℝ) / Real.log (X : ℝ) :=
      div_pos (by exact_mod_cast (show 0 < X by omega)) hlogpos
    have hle1 := hX₀ X hX₀le
    have hle2 := (hX₁ X hX₁le).2
    have hstep : a * (Nat.primeCounting X : ℝ) ≤
        (a * b) * ((X : ℝ) / Real.log (X : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hle2 ha0.le
      have heq3 : a * (b * ((X : ℝ) / Real.log (X : ℝ))) =
          (a * b) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      rwa [heq3] at h
    have hab : a * b < 1 := by
      have h := mul_lt_mul_of_pos_left hba ha0
      rwa [mul_one_div_cancel ha0.ne'] at h
    have hlt : (a * b) * ((X : ℝ) / Real.log (X : ℝ)) <
        (X : ℝ) / Real.log (X : ℝ) := by
      have h := mul_lt_mul_of_pos_right hab ht
      rwa [one_mul] at h
    linarith
  · have ha0le : a ≤ 0 := le_of_not_gt ha0
    set X : ℕ := max X₀ 3 with hXdef
    have hX₀le : X₀ ≤ X := le_max_left _ _
    have hX3 : 3 ≤ X := le_max_right _ _
    have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have ht : (0 : ℝ) < (X : ℝ) / Real.log (X : ℝ) :=
      div_pos (by exact_mod_cast (show 0 < X by omega)) hlogpos
    have hle1 := hX₀ X hX₀le
    have hle0 : a * (Nat.primeCounting X : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha0le (Nat.cast_nonneg _)
    linarith

/-! ## Budget sharpness in π-units (Phase 230, Tier B) -/

/-- **Residual positivity iff `c < δ/2` (Phase 230, Tier B):** the
sector budget `margin − deviation − 3η` (three absorbable `η·π(X)`
terms) has a positive residual for some `η > 0` iff the π-unit
deviation constant is below the margin `δ/2`.  This is the exact
arithmetic threshold of `sectorGeo230_of_correctedPiConst230`. -/
theorem exists_eta_residual_pos_iff230 {δ c : ℝ} :
    (∃ η : ℝ, 0 < η ∧ 0 < δ / 2 - c - 3 * η) ↔ c < δ / 2 := by
  constructor
  · rintro ⟨η, hη, h⟩
    linarith
  · intro h
    exact ⟨(δ / 2 - c) / 6, by linarith, by linarith⟩

/-! ## Scale strictness (Phase 230, Tier B) -/

/-- **A constant scale `c·X/log X` is not `O(X/(log X)²)` (Phase 230,
Tier B, new):** for `c > 0` no fixed `C` bounds `c·(X/log X)` by
`C·X/(log X)²` eventually, since the ratio is `log X → ∞`.  Hence
the constant-form geometric input of Phase 229/230 does not imply
the old pointwise scale of `KummerSignedRemainder220` at scale level,
even though it closes the sector budget (single margin `δ/2`). -/
theorem scale_const_mul_X_div_log_not_old230 {c : ℝ} (hc : 0 < c) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * ((X : ℝ) / Real.log (X : ℝ)) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  rintro ⟨C, hC, X₀, hf⟩
  obtain ⟨Xlog, hXlog⟩ := exists_forall_log_ge (C / c + 1)
  set X : ℕ := max (max X₀ Xlog) 3 with hXdef
  have hX₀le : X₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hXlogle : Xlog ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX3 : 3 ≤ X := le_max_right _ _
  have hlogge : C / c + 1 ≤ Real.log (X : ℝ) := hXlog X hXlogle
  have hCpos : (0 : ℝ) < C / c + 1 := by
    have : (0 : ℝ) < C / c := div_pos hC hc
    linarith
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := lt_of_lt_of_le hCpos hlogge
  have ht : (0 : ℝ) < (X : ℝ) / Real.log (X : ℝ) :=
    div_pos (by exact_mod_cast (show 0 < X by omega)) hlogpos
  have h := hf X hX₀le
  have heqR : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
      (C / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
    field_simp [hlogpos.ne']
  rw [heqR] at h
  have hcle : c ≤ C / Real.log (X : ℝ) := le_of_mul_le_mul_right h ht
  have hclog : c * Real.log (X : ℝ) ≤ C := (le_div_iff₀ hlogpos).mp hcle
  have hlogle : Real.log (X : ℝ) ≤ C / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact hclog
  linarith

/-- **The three-half scale separates little-o from the old scale
(Phase 230, Tier B; cited):** `X/(log X·√(log X))` is `o(X/log X)`
(Phase 228 `scale_X_div_log_three_half228_littleO`) but not
`O(X/(logX)²)` (Phase 228 `scale_X_div_log_three_half228_not_old`).
Hence the geometric little-o condition of Phase 228 is strictly
weaker than the pointwise `O(X/(logX)²)` condition of
`KummerSignedRemainder220` as a scale scheme. -/
theorem scale_three_half_separates230 :
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) / (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) ≤
        ε * ((X : ℝ) / Real.log (X : ℝ))) ∧
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) / (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
  ⟨scale_X_div_log_three_half228_littleO,
    scale_X_div_log_three_half228_not_old⟩

/-- **The constant scale separates from both stricter scales
(Phase 230, Tier B):** for `c > 0`, `c·X/log X` is neither
`O(X/(logX)²)` (`scale_const_mul_X_div_log_not_old230`, new) nor
`o(X/log X)` (Phase 229 `scale_const_not_littleO229`).  The constant
form is therefore strictly weaker than the old pointwise form and
strictly weaker than the geometric little-o form, as a scale scheme;
its sufficiency downstream comes solely from the single sector
margin budget `c < δ/2`. -/
theorem const_scale_separates230 {c : ℝ} (hc : 0 < c) :
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * ((X : ℝ) / Real.log (X : ℝ)) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ∧
    (¬ ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * ((X : ℝ) / Real.log (X : ℝ)) ≤ ε * ((X : ℝ) / Real.log (X : ℝ))) :=
  ⟨scale_const_mul_X_div_log_not_old230 hc, scale_const_not_littleO229 hc⟩

/-! ## Corrected conversions at the sharp factor (Phase 230) -/

/-- **Corrected π-constant from the `X/log X` corrected constant,
at any factor `a > 1` (Phase 230):**
`CorrectedGeoConstAt229 k C ⟹ CorrectedGeoPiConstAt230 k (C·a)`,
by `X/log X ≤ a·π(X)` eventually (`X_div_log_le_mul_primeCounting230`)
along the same geometric subsequence.  The loss `a` is arbitrarily
close to `1`; compare Phase 229, where the factor `2` was forced by
`primeCounting_bounds_eventually`. -/
theorem correctedGeoPiConst230_of_correctedGeoConst229 {k : ℤ} {C a : ℝ}
    (hC : 0 ≤ C) (ha : 1 < a) (h : CorrectedGeoConstAt229 k C) :
    CorrectedGeoPiConstAt230 k (C * a) := by
  classical
  obtain ⟨Y, R, j₁, hY, hR, hb⟩ := h
  obtain ⟨X₀, hX₀⟩ := X_div_log_le_mul_primeCounting230 ha
  obtain ⟨j₂, hj₂⟩ := geo_eventually_ge228 hY hR X₀
  refine ⟨Y, R, max j₁ j₂, hY, hR, fun j hj => ?_⟩
  have hj₁ : j₁ ≤ j := le_trans (le_max_left _ _) hj
  have hj₂' : j₂ ≤ j := le_trans (le_max_right _ _) hj
  have hX₀le : X₀ ≤ Y * R ^ j := hj₂ j hj₂'
  have hb1 : sectorDev230 k (Y * R ^ j) ≤
      C * (((Y * R ^ j : ℕ) : ℝ) / Real.log ((Y * R ^ j : ℕ) : ℝ)) :=
    hb j hj₁
  have hconv : ((Y * R ^ j : ℕ) : ℝ) /
        Real.log ((Y * R ^ j : ℕ) : ℝ) ≤
      a * (Nat.primeCounting (Y * R ^ j) : ℝ) := hX₀ _ hX₀le
  calc sectorDev230 k (Y * R ^ j)
      ≤ C * (((Y * R ^ j : ℕ) : ℝ) /
          Real.log ((Y * R ^ j : ℕ) : ℝ)) := hb1
    _ ≤ C * (a * (Nat.primeCounting (Y * R ^ j) : ℝ)) :=
        mul_le_mul_of_nonneg_left hconv hC
    _ = (C * a) * (Nat.primeCounting (Y * R ^ j) : ℝ) := by ring

/-- **Some π-constant below any strict bound (Phase 230):** if the
corrected `X/log X` constant satisfies `C < B` (`C ≥ 0`), then there
is a π-unit constant `cπ < B` with `CorrectedGeoPiConstAt230 k cπ`
(midpoint `cπ = (C+B)/2`, conversion factor `a = cπ/C > 1`; the
`C = 0` case is `cπ = 0`).  This is the step that moves the threshold
from `δ/4` (Phase 229) to `δ/2`: the conversion factor can be chosen
after `C`, arbitrarily close to `1`. -/
theorem exists_correctedGeoPiConst230_of_correctedGeoConst229 {k : ℤ}
    {C B : ℝ} (hC : 0 ≤ C) (hCB : C < B)
    (h : CorrectedGeoConstAt229 k C) :
    ∃ cπ : ℝ, 0 ≤ cπ ∧ cπ < B ∧ CorrectedGeoPiConstAt230 k cπ := by
  classical
  by_cases hC0 : C = 0
  · refine ⟨0, le_refl 0, by linarith, ?_⟩
    obtain ⟨Y, R, j₀, hY, hR, hb⟩ := h
    refine ⟨Y, R, j₀, hY, hR, fun j hj => ?_⟩
    have hb1 := hb j hj
    rw [hC0, zero_mul] at hb1
    have hb2 : sectorDev230 k (Y * R ^ j) ≤ (0 : ℝ) := hb1
    simpa only [zero_mul] using hb2
  · have hCpos : (0 : ℝ) < C :=
      lt_of_le_of_ne hC (fun e => hC0 e.symm)
    set m : ℝ := (C + B) / 2 with hmdef
    have hmC : C < m := by
      rw [hmdef]
      linarith
    have hmB : m < B := by
      rw [hmdef]
      linarith
    have ha : (1 : ℝ) < m / C := by
      rw [lt_div_iff₀ hCpos]
      linarith
    have hpi : CorrectedGeoPiConstAt230 k (C * (m / C)) :=
      correctedGeoPiConst230_of_correctedGeoConst229 hC ha h
    have heq : C * (m / C) = m := by
      field_simp [hCpos.ne']
    obtain ⟨Y, R, j₀, hY, hR, hb⟩ := hpi
    refine ⟨m, by linarith, hmB, Y, R, j₀, hY, hR,
      fun j hj => ?_⟩
    have hb1 := hb j hj
    rw [heq] at hb1
    exact hb1

/-! ## Sector density at the sharp budget (Phase 230, Tier A) -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Sector density on a geometric subsequence from a π-unit
corrected constant below `δ/2` (Phase 230, Tier A):** given the
FinPass margin `(δ/2)·π(X) ≤ finPass` (`δ > 0`) and
`CorrectedGeoPiConstAt230 k cπ` with `0 ≤ cπ < δ/2`, the sector count
is `≥ ((δ/2−cπ)/4)·π(X)` along a geometric subsequence
(`SectorGeo228 k`).  Proof: Phase 229's
`sectorGeo229_of_correctedConst229` with the deviation budget read
directly in π-units — main tail and exception term each
`≤ (s/4)·π(X)` (absorbable, at `η = s/4` for `s = δ/2−cπ`), deviation
`≤ cπ·π(X)` (the fixed term, no conversion factor), large tail
`≤ (s/4)·π(X)`; subtracting from the `δ/2` margin leaves `(s/4)·π(X)`.
The threshold `cπ < δ/2` is exact for this budget
(`exists_eta_residual_pos_iff230`). -/
theorem sectorGeo230_of_correctedPiConst230 {k : ℤ} {δ cπ : ℝ}
    (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (_hδ : 0 < δ) (_hcnn : 0 ≤ cπ) (hcδ : cπ < δ / 2)
    (hfinLB : ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (δ / 2) * (Nat.primeCounting X : ℝ) ≤
        ((finPassFour k X y₁).card : ℝ))
    (hCorr : CorrectedGeoPiConstAt230 k cπ) :
    SectorGeo228 k := by
  classical
  obtain ⟨y₀s, hy₀s1, hfinLB'⟩ := hfinLB
  obtain ⟨Y, R, j₁, hY, hR, hCorrB⟩ := hCorr
  set slack : ℝ := δ / 2 - cπ with hslackdef
  have hslack : 0 < slack := by
    rw [hslackdef]
    linarith
  set η : ℝ := slack / 4 with hηdef
  have hη : 0 < η := by
    rw [hηdef]
    linarith
  set CE : ℝ := ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) with hCEdef
  have hCEpos : (0 : ℝ) < CE := by
    rw [hCEdef]
    exact_mod_cast (by omega : 0 < 4 + k.natAbs.primeFactors.card)
  set y₀a : ℕ := max 3 (⌈5 / η⌉₊ + 1) with hy₀adef
  set y₀ : ℕ := max y₀s y₀a with hy₀def
  have hy₀s_le : y₀s ≤ y₀ := le_max_left _ _
  have hy₀a_le : y₀a ≤ y₀ := le_max_right _ _
  have hy₀1 : 1 ≤ y₀ := le_trans hy₀s1 hy₀s_le
  have hy₀pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have hInvy₀ : (1 : ℝ) / (y₀ : ℝ) ≤ η / 5 := by
    have hgt : (5 : ℝ) / η < (y₀ : ℝ) := by
      have h1 : (5 : ℝ) / η ≤ (⌈5 / η⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈5 / η⌉₊ + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) := by
        exact_mod_cast le_trans (le_max_right (3 : ℕ) _) hy₀a_le
      have h3 : (5 : ℝ) / η < ((⌈5 / η⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1]
      linarith [h2, h3]
    have h4 : (5 : ℝ) < (y₀ : ℝ) * η := (div_lt_iff₀ hη).mp hgt
    have hlt : (1 : ℝ) / (y₀ : ℝ) < η / 5 := by
      rw [div_lt_iff₀ hy₀pos]
      nlinarith [h4]
    exact hlt.le
  obtain ⟨X₁, hX₁⟩ := exists_forall_primeCounting_ge
  obtain ⟨X₂, hX₂⟩ := eventually_log_cube_le
    (show (0 : ℝ) < η / (4 * CE) from div_pos hη (mul_pos (by norm_num) hCEpos))
  obtain ⟨X₀fin, hfin⟩ := hfinLB' y₀ hy₀s_le
  obtain ⟨X₂L, hLarge⟩ := (LargeTailHypFour_of_ne hk1 hkm1) η hη
  obtain ⟨j₂, hj₂⟩ := geo_eventually_ge228 hY hR
    (max (max X₁ X₂) (max X₀fin X₂L))
  refine ⟨slack / 4, by linarith, Y, R, max j₁ j₂, hY, hR, fun j hj => ?_⟩
  set X : ℕ := Y * R ^ j with hXdef
  have hj₁ : j₁ ≤ j := le_trans (le_max_left _ _) hj
  have hj₂' : j₂ ≤ j := le_trans (le_max_right _ _) hj
  have hMX : max (max X₁ X₂) (max X₀fin X₂L) ≤ X := hj₂ j hj₂'
  have hX1' : X₁ ≤ X :=
    le_trans (le_max_left X₁ X₂) (le_trans (le_max_left _ _) hMX)
  have hX2' : X₂ ≤ X :=
    le_trans (le_max_right X₁ X₂) (le_trans (le_max_left _ _) hMX)
  have hXfin : X₀fin ≤ X :=
    le_trans (le_max_left X₀fin X₂L) (le_trans (le_max_right _ _) hMX)
  have hXX₂L : X₂L ≤ X :=
    le_trans (le_max_right X₀fin X₂L) (le_trans (le_max_right _ _) hMX)
  obtain ⟨hX16, hπX⟩ := hX₁ X hX1'
  obtain ⟨hlog1, hlogcube⟩ := hX₂ X hX2'
  have hFinX := hfin X hXfin
  have hLargeX := hLarge X hXX₂L
  have hbound := finPass_card_le k X y₀
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsqrtlog2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    sqrt_mul_log_ge_two hX16
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hXlog_le : (X : ℝ) / Real.log (X : ℝ) ≤ 2 * (Nat.primeCounting X : ℝ) := by
    have heq : (X : ℝ) / (2 * Real.log (X : ℝ)) =
        (1 / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp
    rw [heq] at hπX
    linarith
  set S := (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)) with hSdef
  have hXlognn : (0 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (by exact_mod_cast Nat.zero_le X) hlogX.le
  have hsubset : S ⊆ levelRange169 X := by
    intro ℓ hℓ
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓ
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓ
    exact mem_levelRange169.mpr ⟨by omega, hℓX, hℓprime, hℓZ⟩
  have hper : ∀ ℓ ∈ S, (badFour k X ℓ : ℝ) ≤
      ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) +
        (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|) + CE := by
    intro ℓ hℓS
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓS
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓS
    have hℓ3 : 3 ≤ ℓ := by omega
    have hℓ3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    have hℓposR : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have hℓ1ne : ((ℓ : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
    have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓposR
    have hAnn : (0 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := hXlognn
    have heqmain : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
        ((X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) := by
      have hℓ2 : ((ℓ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hℓne
      field_simp [hℓ2, hlogX.ne']
    have hmain4le : (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
        (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) := by
      have e4 : (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
        field_simp [hℓne, hℓ1ne, hlogX.ne']
      have eN : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2) := by
        field_simp [hℓne, hlogX.ne']
      have hden : (2 / 3 : ℝ) * (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 3) :=
          mul_nonneg hℓposR.le (by linarith)
        nlinarith [hnn]
      calc (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))
          = ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := e4
        _ ≤ ((X : ℝ) / Real.log (X : ℝ)) / ((2 / 3 : ℝ) * (ℓ : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left hAnn (by positivity) hden
        _ = (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) := by
            rw [eN]
            field_simp [hℓne]
    have hmainkle : (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
        (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
      have ek : (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
        field_simp [hℓne, hℓ1ne, hlogX.ne']
      have eN : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2) := by
        field_simp [hℓne, hlogX.ne']
      have hden : (ℓ : ℝ) ^ 2 ≤ 2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) :=
          mul_nonneg hℓposR.le (by linarith)
        nlinarith [hnn]
      rw [ek, eN]
      exact div_le_div_of_nonneg_left hAnn (by positivity) hden
    have hsplit4le : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) ≤
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) +
          |((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| := by
      have h := le_abs_self (((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)))
      linarith
    have hsplitkle : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) ≤
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) +
          |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| := by
      have h := le_abs_self (((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)))
      linarith
    have e1 : ((bad4SetFour k X ℓ).card : ℝ) ≤
        (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) +
          |((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
          ((E4' ℓ k).card : ℝ) := by
      have h1R : ((bad4SetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (M4 ℓ k) X).card : ℝ) + ((E4' ℓ k).card : ℝ) := by
        exact_mod_cast card_bad4SetFour'_le hℓprime hk X
      linarith [hsplit4le, h1R, hmain4le]
    have e2 : ((badkSetFour k X ℓ).card : ℝ) ≤
        ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) +
          |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
          ((Ek' ℓ k).card : ℝ) := by
      have h1R : ((badkSetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (Mk ℓ k) X).card : ℝ) + ((Ek' ℓ k).card : ℝ) := by
        exact_mod_cast card_badkSetFour'_le hℓprime hk X
      linarith [hsplitkle, h1R, hmainkle]
    have e3 : ((E4' ℓ k).card : ℝ) + ((Ek' ℓ k).card : ℝ) ≤ CE := by
      rw [hCEdef]
      exact_mod_cast card_E4'_add_card_Ek'_le hℓprime hk
    rw [badFour]
    push_cast
    have h2A : (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) +
          ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) =
        ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) := by
      rw [heqmain]
      ring
    linarith [e1, e2, e3, h2A]
  have hsum1 : (∑ ℓ ∈ S, (badFour k X ℓ : ℝ)) ≤
      (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
        (∑ ℓ ∈ S,
          (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
              (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
           |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
              (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) +
        ∑ _ℓ ∈ S, CE := by
    calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
        ≤ ∑ ℓ ∈ S, (((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) +
            (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
             |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|) + CE) :=
          Finset.sum_le_sum hper
      _ = (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
            (∑ ℓ ∈ S,
              (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                  (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
               |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                  (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) +
            ∑ _ℓ ∈ S, CE := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hinv : (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤ 1 / (y₀ : ℝ) := by
    rw [hSdef]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ℓ _ _ => by positivity)) ?_
    exact sum_inv_sq_le hy₀1
  have hfirst : (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) ≤
      η * (Nat.primeCounting X : ℝ) := by
    have hcoefnn : (0 : ℝ) ≤ (5 / 2) * ((X : ℝ) / Real.log (X : ℝ)) :=
      mul_nonneg (by norm_num) hXlognn
    calc (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2))
        = ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (y₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv hcoefnn
      _ = (5 / 2) * (1 / (y₀ : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ (5 / 2) * (1 / (y₀ : ℝ)) * (2 * (Nat.primeCounting X : ℝ)) :=
          mul_le_mul_of_nonneg_left hXlog_le
            (mul_nonneg (by norm_num) (by positivity))
      _ = 5 * (1 / (y₀ : ℝ)) * (Nat.primeCounting X : ℝ) := by ring
      _ ≤ 5 * (η / 5) * (Nat.primeCounting X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInvy₀ (by norm_num)) hπnn
      _ = η * (Nat.primeCounting X : ℝ) := by ring
  have herr_final :
      (∑ ℓ ∈ S,
        (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) ≤
        cπ * (Nat.primeCounting X : ℝ) := by
    refine le_trans ?_ (hCorrB j hj₁)
    refine Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun ℓ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hScard : (S.card : ℝ) ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have hsub : S ⊆ Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1) := by
      intro ℓ hℓ
      rw [hSdef, Finset.mem_filter] at hℓ
      obtain ⟨-, -, hℓZ⟩ := hℓ
      rw [Finset.mem_range]
      have hle : ℓ ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ := by
        have h1 : (ℓ : ℝ) ≤ (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℝ) :=
          le_trans hℓZ (Nat.le_ceil _)
        exact_mod_cast h1
      omega
    have hcard1 : S.card ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := by
      calc S.card ≤ (Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1)).card :=
            Finset.card_le_card hsub
        _ = ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := Finset.card_range _
    have hceil : ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℕ) : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 1 := by
      have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) from
        mul_nonneg (Real.sqrt_nonneg _) hlogX.le)
      linarith [h.le]
    have hcard1R : (S.card : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 2 := by
      have h1 : (S.card : ℝ) ≤
          ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard1
      push_cast at h1
      linarith [h1, hceil]
    linarith [hcard1R, hsqrtlog2]
  have hexc_final : (∑ _ℓ ∈ S, CE) ≤ η * (Nat.primeCounting X : ℝ) := by
    have hconst : (∑ _ℓ ∈ S, CE) = (S.card : ℝ) * CE := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hstep1 : (S.card : ℝ) * CE ≤
        (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE :=
      mul_le_mul_of_nonneg_right hScard hCEpos.le
    refine le_trans hstep1 ?_
    have hkey : (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE ≤
        η * ((X : ℝ) / (2 * Real.log (X : ℝ))) := by
      have heq2 : η * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
          (η * (X : ℝ)) / (2 * Real.log (X : ℝ)) := by ring
      rw [heq2, le_div_iff₀ (by linarith [hlogX] : (0 : ℝ) < 2 * Real.log (X : ℝ))]
      have hlog23 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by
        calc (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ 2 * 1 := by ring
          _ ≤ (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_left hlog1 (pow_nonneg hlogX.le 2)
          _ = (Real.log (X : ℝ)) ^ 3 := by ring
      have hsnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
      have hs2 : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) :=
        Real.sq_sqrt (by exact_mod_cast Nat.zero_le X)
      have hcoef : 4 * CE * (η / (4 * CE)) = η := by
        field_simp
      calc (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE *
              (2 * Real.log (X : ℝ))
          = 4 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) := by ring
        _ ≤ 4 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by
            have h1 : 4 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) ≤
                4 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hsnn
              exact mul_le_mul_of_nonneg_left hlog23 (by positivity)
            exact h1
        _ ≤ 4 * CE * ((η / (4 * CE)) * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogcube (by positivity)) hsnn
        _ = η * (X : ℝ) := by
            have heq3 : 4 * CE * ((η / (4 * CE)) * Real.sqrt (X : ℝ)) *
                  Real.sqrt (X : ℝ) =
                (4 * CE * (η / (4 * CE))) * (Real.sqrt (X : ℝ)) ^ 2 := by ring
            rw [heq3, hcoef, hs2]
    exact le_trans hkey (mul_le_mul_of_nonneg_left hπX hη.le)
  have hbad : (∑ ℓ ∈ S, (badFour k X ℓ : ℝ)) ≤
      η * (Nat.primeCounting X : ℝ) + cπ * (Nat.primeCounting X : ℝ) +
        η * (Nat.primeCounting X : ℝ) := by
    calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
        ≤ (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
            (∑ ℓ ∈ S,
              (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                  (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
               |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                  (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) +
            ∑ _ℓ ∈ S, CE := hsum1
      _ ≤ η * (Nat.primeCounting X : ℝ) + cπ * (Nat.primeCounting X : ℝ) +
            η * (Nat.primeCounting X : ℝ) :=
          add_le_add (add_le_add hfirst herr_final) hexc_final
  have hδ2 : δ / 2 = slack + cπ := by
    rw [hslackdef]
    ring
  rw [hηdef] at hbad hLargeX
  rw [hδ2] at hFinX
  have hSge : (slack / 4) * (Nat.primeCounting X : ℝ) ≤
      ((sectorLeFour k X).card : ℝ) := by
    linarith [hFinX, hbound, hbad, hLargeX]
  exact hSge

/-! ## Density, bundled downgrades, and terminal masters (Phase 230) -/

/-- **Density from a π-unit sector-deviation constant (Phase 230,
Tier A; the deliverable):** given the FinPass margin
`(δ/2)·π(X) ≤ finPass` (`δ > 0`) and a geometric subsequence along
which `|sectorDev230 k (Y·R^j)| ≤ c·π(Y·R^j)` for all large `j`, with
**`c < δ/2`** (i.e. `c` below the margin `μ = δ/2`), then
`DensityHypFour k`.  The constant `c_star = δ/2` is exact for this
budget (`exists_eta_residual_pos_iff230`): the three remaining terms
are `η·π(X)` for arbitrary `η > 0`, so a positive sector density
survives iff `δ/2 − c > 0`.  `sectorDev230 ≥ 0`, so the absolute
value is the sum itself.  Phase 228's `density228_of_sectorGeo228`
then upgrades geometric density to all large `X` (loss `4R`, no
threshold impact). -/
theorem density_of_geoConst230 {k : ℤ} {δ c : ℝ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hδ : 0 < δ) (hcnn : 0 ≤ c) (hcδ : c < δ / 2)
    (hfinLB : ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (δ / 2) * (Nat.primeCounting X : ℝ) ≤
        ((finPassFour k X y₁).card : ℝ))
    (hdev : ∃ Y R j₀ : ℕ, 1 ≤ Y ∧ 2 ≤ R ∧ ∀ j ≥ j₀,
      |sectorDev230 k (Y * R ^ j)| ≤
        c * (Nat.primeCounting (Y * R ^ j) : ℝ)) :
    DensityHypFour k := by
  have hCorr : CorrectedGeoPiConstAt230 k c := by
    obtain ⟨Y, R, j₀, hY, hR, hb⟩ := hdev
    exact ⟨Y, R, j₀, hY, hR, fun j hj =>
      le_trans (le_abs_self _) (hb j hj)⟩
  have hSec : SectorGeo228 k :=
    sectorGeo230_of_correctedPiConst230 hk0 hk1 hkm1 hδ hcnn hcδ hfinLB hCorr
  exact density228_of_sectorGeo228 hSec

/-- **Sector split + geometric little-o imply the bundled sharp
input (Phase 230):** take `δ` from
`finPass_lower_bound_of_SectorSplitHypFour` and `c = δ/4 < δ/2` (the
constant form at `c` is the geometric little-o at `ε = c`).  Note
`c = δ/4` already satisfies the sharp threshold; Phase 229 used
`δ/8` only because its route threshold was `δ/4`. -/
theorem geoConst230_of_sectorSplit_geo228 {k : ℤ}
    (hsplit : SectorSplitHypFour k) (hgeo : KummerSignedRemainderGeo228 k) :
    KummerSignedRemainderGeoConst230 k := by
  obtain ⟨δ, hδ, y₀s, hy₀s, hfinLB⟩ :=
    finPass_lower_bound_of_SectorSplitHypFour hsplit
  exact ⟨δ, δ / 4, hδ, by linarith, by linarith, ⟨y₀s, hy₀s, hfinLB⟩,
    geoConstAt229_of_geo228 (by linarith) hgeo⟩

/-- **Phase 225 named chi-square package implies the bundled sharp
input (Phase 230), given `SectorSplitHypFour`:** by composing
`master_of_named228` with `geoConst230_of_sectorSplit_geo228`. -/
theorem master_of_named230 {k : ℤ} (hk : k ≠ 0)
    (hkchi : KChiSqOnly225 k) (h4 : FourPartHyp225 k)
    (hsplit : SectorSplitHypFour k) :
    KummerSignedRemainderGeoConst230 k :=
  geoConst230_of_sectorSplit_geo228 hsplit (master_of_named228 hk hkchi h4)

/-- **Density from the bundled sharp constant input (Phase 230,
Tier A):** `APDevSmallHyp172 k + KummerSignedRemainderGeoConst230 k
⟹ DensityHypFour k`, at the sharpened threshold `c < δ/2` in
`X/log X`-units (Phase 229: `c < δ/4`).  Choose
`ηc = (δ/2 − c)/3 > 0`; the corrected constant `C = c + 2ηc` satisfies
`C < δ/2` (`correctedGeoConst229_of_geoConstAt229`), the sharp π
conversion gives a π-constant `cπ` with `C`-loss arbitrarily close
to `1` and `cπ < δ/2` (`exists_correctedGeoPiConst230_…`), and
`sectorGeo230_of_correctedPiConst230` + `density228_of_sectorGeo228`
conclude.  In the situation of `density228_of_sectorGeo228` the
sector margin enters only through `δ/2`; the block ratio `R` costs
the harmless factor `4R` in the final density constant. -/
theorem density_of_geoConstSharp230 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeoConst230 k) :
    DensityHypFour k := by
  obtain ⟨δ, c, hδ, hcpos, hcδ, hfinLB, hSAt⟩ := hS
  set ηc : ℝ := (δ / 2 - c) / 3 with hηcdef
  have hηc : 0 < ηc := by
    rw [hηcdef]
    linarith
  have hCorr : CorrectedGeoConstAt229 k (c + 2 * ηc) :=
    correctedGeoConst229_of_geoConstAt229 hk0 hηc hAP hSAt
  have hCnn : (0 : ℝ) ≤ c + 2 * ηc := by linarith [hcpos.le, hηc.le]
  have hCB : c + 2 * ηc < δ / 2 := by
    rw [hηcdef]
    linarith
  obtain ⟨cπ, hcπnn, hcπδ, hCorrπ⟩ :=
    exists_correctedGeoPiConst230_of_correctedGeoConst229 hCnn hCB hCorr
  have hSec : SectorGeo228 k :=
    sectorGeo230_of_correctedPiConst230 hk0 hk1 hkm1 hδ hcπnn hcπδ
      hfinLB hCorrπ
  exact density228_of_sectorGeo228 hSec

/-- **Terminal master from the bundled sharp constant input, weak-signed
`PPowHyp219` form (Phase 230, Tier A as an implication):**
`APDevSmallHyp172` + `KummerSignedRemainderGeoConst230`
(small-constant geometric signed remainder, `c < δ/2` for the bundled
FinPass margin `δ`, in `X/log X`-units) + `WeakSignedEquidFour168 k d`,
`d > 0`, + `PPowHyp219` ⟹ `(A k).Infinite`.  As in Phase 229, the
finite side's role in the density step is exactly the FinPass-margin
conjunct bundled into the input (`geoConst230_of_sectorSplit_geo228`
shows it is supplied by `SectorSplitHypFour` in the Phase 228
situation).  Conditional on the named inputs; no infinitude is
claimed unconditionally. -/
theorem A_infinite_of_KummerSignedGeoConst230_weakSigned_PPowHyp219 {k : ℤ}
    {d : ℝ} (hd : 0 < d)
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeoConst230 k)
    (hsigned : WeakSignedEquidFour168 k d) (hppow : PPowHyp219 k) :
    (A k).Infinite := by
  have hDensity : DensityHypFour k :=
    density_of_geoConstSharp230 hk0 hk1 hkm1 hAP hS
  have htend : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_DensityHyp hDensity
  have hmain : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop :=
    tendsto_mainFour_of_PPowHyp219_of_tendsto_sumInvPrimeFour hk0 hppow htend
  have hnu : Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop :=
    tendsto_nuSumFour_of_tendsto_mainFour_of_weakSigned168 hd hmain hsigned
  have hsol : (solutionSet k).Infinite :=
    solutionSet_infinite_of_tendsto_nuSumFour hkeven hk0 hnu
  rw [← solutionSet_eq_A hk1]
  exact hsol

/-- **Terminal master from the bundled sharp constant input, sharp
signed form (Phase 230):** the same master with
`SignedEquidHypFour k` (the `d=1/2` bridge, Phase 168). -/
theorem A_infinite_of_KummerSignedGeoConst230_SignedEquid_PPowHyp219 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeoConst230 k)
    (hsigned : SignedEquidHypFour k) (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  A_infinite_of_KummerSignedGeoConst230_weakSigned_PPowHyp219 (by norm_num)
    hk1 hkm1 hk0 hkeven hAP hS
    ((signedEquidHypFour_iff_weakHalf168 k).mp hsigned) hppow

/-- **Bridge (Phase 230):** the Phase 228 finite-side master
recovered through the sharp constant bundle — finite side
(`HrAll`, `DeltaBasePosFour`) + `APDevSmallHyp172` +
`KummerSignedRemainderGeo228` (geometric little-o) +
`SignedEquidHypFour` + `PPowHyp219` ⟹ `(A k).Infinite`, by deriving
`SectorSplitHypFour`, bundling it with the little-o input at
`c = δ/4 < δ/2` (`geoConst230_of_sectorSplit_geo228`), and applying
the sharp constant master.  Shows the sharp bundled form is no
stronger than Phase 228's input whenever the finite side is present,
while a future route proving only a `δ/2`-small geometric constant
feeds the terminal package directly. -/
theorem A_infinite_of_KummerSignedGeoConst230_of_geo228_SignedEquid_PPowHyp219
    {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeo228 k)
    (hsigned : SignedEquidHypFour k) (hppow : PPowHyp219 k) :
    (A k).Infinite := by
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hS230 : KummerSignedRemainderGeoConst230 k :=
    geoConst230_of_sectorSplit_geo228 hsplit hS
  exact A_infinite_of_KummerSignedGeoConst230_SignedEquid_PPowHyp219
    hk0 hk1 hkm1 hkeven hAP hS230 hsigned hppow

/-- **Sharp-constant master at `k = 6` (Phase 230):** conditional
on `APDevSmallHyp172 6`, `KummerSignedRemainderGeoConst230 6`
(bundled `c < δ/2` geometric constant form), `SignedEquidHypFour 6`,
and `PPowHyp219 6` (all open/named). -/
theorem A_six_infinite_of_KummerSignedGeoConst230_PPowHyp219
    (hAP : APDevSmallHyp172 (6 : ℤ))
    (hS : KummerSignedRemainderGeoConst230 (6 : ℤ))
    (hsigned : SignedEquidHypFour (6 : ℤ)) (hppow : PPowHyp219 (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_KummerSignedGeoConst230_SignedEquid_PPowHyp219 (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ hAP hS hsigned hppow

/-- **Sharp-constant master at `k = 10` (Phase 230):** conditional
on `APDevSmallHyp172 10`, `KummerSignedRemainderGeoConst230 10`,
`SignedEquidHypFour 10`, and `PPowHyp219 10` (all open/named). -/
theorem A_ten_infinite_of_KummerSignedGeoConst230_PPowHyp219
    (hAP : APDevSmallHyp172 (10 : ℤ))
    (hS : KummerSignedRemainderGeoConst230 (10 : ℤ))
    (hsigned : SignedEquidHypFour (10 : ℤ)) (hppow : PPowHyp219 (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_KummerSignedGeoConst230_SignedEquid_PPowHyp219 (by norm_num)
    (by norm_num) (by norm_num) ⟨5, by norm_num⟩ hAP hS hsigned hppow

end ProofGen.Erdos479
