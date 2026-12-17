module

public import ProofGen.Erdos479.Phase224CubicReciprocity
public import ProofGen.Erdos479.Phase220Cubic

/-!
# Erdős Problem 479: Phase 225 — the exact `ℓ = 3` term

## Exact target (quoted)

The per-level `ℓ = 3` summand of `kummerDev172` (`Phase172RemainderSplit.lean:133-137`):

```
kummerDev172 X 3 k =
  (2·3)⁻¹ · (∑ j ∈ ((range 6).erase 0).erase 3, ‖kummerCharSum169 X 3 4 (E4' 3 k) j‖)
  + (2·3)⁻¹ · (∑ j ∈ (range 6).erase 0, ‖kummerCharSum169 X 3 k (Ek' 3 k) j‖)
```

`ℓ = 3` is one fixed level (the smallest). If this contribution is
`O(X/(log X)²)` it is a single fixed level of `KummerCharRemainder172`.
The sums run over `p ∈ apFinset169 X 3 E`, i.e. primes `p ≤ X` outside
the exception set `E` with `6 ∣ p − 1` (`p ≡ 1 (mod 6)`).

## What is proved here

**Tier B — exact form of the `ℓ = 3` term (unconditional).**

1. `kummerDev172_three_eq225`: `kummerDev172 X 3 k = threeFourTerm225 X k
   + threeKTerm225 X k`, with index sets `{1,2,4,5}` (for `a = 4`) and
   `{1,2,3,4,5}` (for `a = k`) — the erase-sets at `2·3 = 6` by `decide`.
2. `threeFourTerm225_eq225`: the `a = 4` part collapses to
   `(2/3)·‖S₁«4»‖` (`S_j` the Phase 169 sums), via the generic collapse
   `sum_norm_four_collapse225` (each term has `z³ = 1`, so `S_{j+3} = S_j`,
   `S₂ = conj S₁`, `Σ‖S_j‖ = 4‖S₁‖`). Likewise
   `threeFourTermC225_eq225` for the canonical (repaired) C220 sums.
   Trivially `‖S₁«4»‖ ≤ #AP` (`norm_pow_one_sum_le_card225`), so the
   four-term is `≤ (2/3)·#AP` — the `X/logX` scale, not `X/(logX)²`.
3. Mod-6 part is Dirichlet and proved qualitatively:
   `tendsto_apFinset169_three170` (Phase 170, from Mathlib PNT-AP:
   `#AP · logX/X → 1/2`) and its lower-bound form are restated as
   `apThree_tendsto225` / `apThree_card_lower225`. The congruence
   `6 ∣ p−1 ↔ p % 9 ∈ {1,4,7}` is Phase 223
   (`six_dvd_iff_mod9_prime223`), and no mod-9 (indeed the proved
   statement is at modulus 9) condition decides cubic residuacity
   (`not_exists_mod9_decides_cubic223`, witnesses `7` vs `43`).

**Tier A (conditional) — Eisenstein identification of the residue count.**

Under the named open input `CubicReciprocityHyp224` (Phase 224; proved
equivalent there to `EisensteinCubicFormInput223`):
`cubicResidueAPFinset225_eq_primary225` identifies the cubic-residue AP
count with `#{p ∈ AP₆ : p = N(a,b), a ≡ 2 (mod 3), 6 ∣ b}` (primary
Eisenstein representative), and
`cubicResidueAPFinset225_eq_represented225` with
`#{p ∈ AP₆ : p = x² + 27y²}`; hence its `logX/X`-scale limit is `1/6`
(`tendsto_cubicResiduePrimary225`, from Phase 220's PIT density `1/6`).
In words: `(2/p)₃ = 1` iff `p = x²+27y²` iff primary representative —
conditional on cubic reciprocity in `ℤ[ω]`, which is not in Mathlib.

**Tier A (conditional) — the signed term from count rates.**
`threeSignedFour225 X k := |#cubicResidueAP − #AP/3|` equals
`(2/3)·|Re S₁«4»|` (`threeSignedFour225_eq_re225`, from Phase 220's
`elemSplit_M4_three_real220`). If both counts have
`X/(logX)²`-rate main terms (`APCountRate225`: `#AP = X/(2logX) +
O(X/(logX)²)`; `CubicCountRate225`: `#res = X/(6logX) + O(X/(logX)²)`),
then `threeSignedFour225 = O(X/(logX)²)`
(`threeSignedFour225_le_of_countRates225`). These two rates are named
open Props: Mathlib's PNT-AP is qualitative (no rate), and the tree's
fixed-field PIT (Phase 220) is qualitative for Dedekind zetas.

**Tier C — scale audit (proved analysis).**

- `twoThirds_mul_le_iff225`: `(2/3)·y ≤ C·X/(logX)² ↔ y ≤ (3C/2)·X/(logX)²`.
  So the `X/(logX)²` bound on the four-term is exactly a bound
  `‖S₁‖ ≤ (3C/2)·X/(logX)²` on the single cubic character sum
  `S₁ = Σ_{p≡1(6)} z_p(4)`; relative to `#AP ~ X/(2logX)` this is
  cancellation at relative rate `O(1/logX)`
  (`norm_S1C_relative_audit225`).
- Qualitative `o(X/logX)` does **not** imply `O(X/(logX)²)`:
  `X/(logX·√(logX))` is `o(X/logX)` but not `O(X/(logX)²)`
  (`tendsto_scaleWitness225`, `scaleWitness_not_O225`). Phase 220's
  `Re S₁ = o(X/logX)` is therefore genuinely one `√log`-factor-scale
  short of the needed rate, as a scale statement.

**Tier A (conditional) — Hecke form and the main reduction.**

For the repaired canonical sums `kummerCharSumC220` (Phase 220), let
`threeDevC225` be the canonical analogue of `kummerDev172` at `ℓ = 3`
(`threeFourTermC225 + threeKTermC225`). This is **not** claimed equal
to `kummerDev172`: the 169 values are choice-sensitive (Phase 220Cubic's
`exists_admissible_not_cubic_bound220`: an admissible value satisfying
every 169-spec clause has norm sum `≥ (49/50)·X/logX`, so no
`C·X/(logX)²` bound follows from the spec alone), and the C220 spec is
likewise twist-sensitive (Phase 220Canonical). The missing coherence
input is exactly `KummerReciprocityHyp223RC 3 a` (Phase 223): the
values `z_p(a)²` are the values of one fixed Hecke character `χ` of
`ℚ(ζ₃) = ℚ(ω)` at chosen prime ideals above `p`. Under that hypothesis,
`heckeSum225_eq_kummerC225` identifies the canonical sums with the
Hecke sums `Σ_p (supp_p(a)·χ(𝔭_p)²)^j` (for `a = 4` the supplementary
factor is `1`, `supplementary223_four225`, since `4` is a square; the
identity `(z_p(4) = 1) ↔ (2/p)₃ = 1 ↔ p = x²+27y²` is the Phase 224
bridge, conditional on `CubicReciprocityHyp224`). The remaining
analytic input is named `HeckeThreeRate225 a`: Hecke-PIT-with-rate
bound `O(X/(logX)²)` for those Hecke sums, for every reciprocal
character/choice satisfying the coherence identity. **Main theorem:**
`threeTerm_reduced225` — under `KummerReciprocityHyp223RC 3 4`,
`KummerReciprocityHyp223RC 3 k`, `HeckeThreeRate225 4`,
`HeckeThreeRate225 k` (all named, open), the canonical `ℓ = 3`
contribution `threeDevC225 X k` is `O(X/(logX)²)`.

## Blockers (precise, nothing hidden)

- `HeckeThreeRate225`: open. Mathlib has only the *definition* of
  `NumberField.HeckeCharacter` (`localValue` API, Phase 223 inventory);
  no Hecke prime ideal theorem, with or without rate. Counting primes
  represented by `x²+27y²` with an `X/(logX)²` rate is, via the
  identifications above, exactly this Hecke PIT for `ℚ(ω)` with the
  form (ray-class) character — and the *signed* count alone (Tier A
  count-rate paragraph) sees only `Re S₁`; the full norm `‖S₁‖` needs
  the character to separate the two nonprincipal values `ω, ω²`
  (the `π mod 2` classes over `ℚ(ω)`), which is precisely what the
  Hecke character in `KummerReciprocity223` packages.
- `KummerReciprocityHyp223RC 3 a`: open (cubic reciprocity over
  `ℚ(ω)`; no Eisenstein integers, cubic residue symbol, or power
  reciprocity in Mathlib — Phase 223/224 inventories). The class
  number of `ℚ(ω)` is not in Mathlib either; the ideal-theoretic
  packaging in Phase 223 deliberately avoids any UFD/class-number-1
  input.
- `CubicReciprocityHyp224` / `EisensteinCubicFormInput223`: open,
  equivalent (Phase 224).
- Rates `APCountRate225`, `CubicCountRate225`: open. Mathlib PNT-AP
  (`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`, via Phase 170) is
  qualitative; the tree's Dedekind-zeta PIT (Phases 90+79+45 via
  Phase 220) gives `Re S₁ = o(X/logX)` only, with no
  `X/(logX)²` rate.

Tier summary: **A** = `threeTerm_reduced225` and its two factor lemmas,
`threeSignedFour225_le_of_countRates225`, the Hecke-sum identification,
all conditional on the named inputs above; **B** = exact `ℓ = 3` term
forms (`kummerDev172_three_eq225`, the `(2/3)‖S₁‖` collapses,
supplementary factor at `a = 4`); **C** = scale-audit analysis
(witness function, relative-rate algebra) and the qualitative
PNT-AP density restatements. No infinitude is claimed; Erdős 479
remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. The exact `ℓ = 3` term of `kummerDev172` (Tier B, proved) -/

/-- **The `a = 4` part of the `ℓ = 3` Kummer term (Phase 225):**
`(2·3)⁻¹ · Σ_{j∈{1,2,4,5}} ‖S_j«4»‖`, the first summand of
`kummerDev172 X 3 k` (index set `((range 6).erase 0).erase 3`). -/
noncomputable def threeFourTerm225 (X : ℕ) (k : ℤ) : ℝ :=
  (2 * (3 : ℝ))⁻¹ * (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
    ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j‖)

/-- **The `a = k` part of the `ℓ = 3` Kummer term (Phase 225):**
`(2·3)⁻¹ · Σ_{j∈{1,2,3,4,5}} ‖S_j«k»‖`, the second summand of
`kummerDev172 X 3 k` (index set `(range 6).erase 0`). -/
noncomputable def threeKTerm225 (X : ℕ) (k : ℤ) : ℝ :=
  (2 * (3 : ℝ))⁻¹ * (∑ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
    ‖kummerCharSum169 X 3 k (Ek' 3 k) j‖)

/-- **Exact `ℓ = 3` term (Phase 225, proved):** `kummerDev172 X 3 k`
is the sum of its two named parts above. The index-set identifications
`((range 6).erase 0).erase 3 = {1,2,4,5}` and
`(range 6).erase 0 = {1,2,3,4,5}` are finite checks. -/
theorem kummerDev172_three_eq225 (X : ℕ) (k : ℤ) :
    kummerDev172 X 3 k = threeFourTerm225 X k + threeKTerm225 X k := by
  have h1 : ((Finset.range (2 * 3)).erase 0).erase 3 =
      ({1, 2, 4, 5} : Finset ℕ) := by decide
  have h2 : (Finset.range (2 * 3)).erase 0 =
      ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  unfold kummerDev172 threeFourTerm225 threeKTerm225
  rw [h1, h2]
  norm_num

theorem threeFourTerm225_nonneg225 (X : ℕ) (k : ℤ) :
    0 ≤ threeFourTerm225 X k := by
  unfold threeFourTerm225
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => norm_nonneg _)

theorem threeKTerm225_nonneg225 (X : ℕ) (k : ℤ) :
    0 ≤ threeKTerm225 X k := by
  unfold threeKTerm225
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => norm_nonneg _)

/-! ## 2. Generic collapse at `z³ = 1` (Tier B, proved) -/

/-- `‖z‖ = 1` from `z³ = 1` (Phase 225; the Phase 220 argument). -/
theorem norm_eq_one_of_pow_three225 {z : ℂ} (hz : z ^ 3 = 1) : ‖z‖ = 1 := by
  have hnorm3 : ‖z‖ ^ 3 = 1 := by
    rw [← norm_pow, hz, norm_one]
  have hnn : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hfact : (‖z‖ - 1) * (‖z‖ ^ 2 + ‖z‖ + 1) = 0 := by
    have h : (‖z‖ - 1) * (‖z‖ ^ 2 + ‖z‖ + 1) = ‖z‖ ^ 3 - 1 := by ring
    rw [h, hnorm3, sub_self]
  rcases mul_eq_zero.mp hfact with h | h
  · linarith
  · have hpos : (0 : ℝ) < ‖z‖ ^ 2 + ‖z‖ + 1 := by positivity
    linarith

/-- `conj z = z²` from `z³ = 1` (Phase 225). -/
theorem conj_eq_sq_of_pow_three225 {z : ℂ} (hz : z ^ 3 = 1) :
    (starRingEnd ℂ) z = z ^ 2 := by
  have hnorm : ‖z‖ = 1 := norm_eq_one_of_pow_three225 hz
  have hinv : z⁻¹ = z ^ 2 := by
    have hmul : z ^ 2 * z = 1 := by
      calc z ^ 2 * z = z ^ 3 := by ring
        _ = 1 := hz
    exact inv_eq_of_mul_eq_one_left hmul
  rw [← Complex.inv_eq_conj hnorm, hinv]

/-- **Norm-sum collapse at `z³ = 1` (Phase 225, proved):** for values
`z p` with `(z p)³ = 1` on `s`,
`Σ_{j∈{1,2,4,5}} ‖Σ_{p∈s} (z p)^j‖ = 4·‖Σ_{p∈s} z p‖`
(periodicity `S_{j+3} = S_j` and `S₂ = conj S₁`). -/
theorem sum_norm_four_collapse225 {s : Finset ℕ} {z : ℕ → ℂ}
    (hz : ∀ p ∈ s, (z p) ^ 3 = 1) :
    (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ), ‖∑ p ∈ s, (z p) ^ j‖) =
      4 * ‖∑ p ∈ s, (z p) ^ 1‖ := by
  have hper : ∀ j : ℕ, (∑ p ∈ s, (z p) ^ (j + 3)) = ∑ p ∈ s, (z p) ^ j := by
    intro j
    apply Finset.sum_congr rfl
    intro p hp
    rw [pow_add, hz p hp, mul_one]
  have h4 : (∑ p ∈ s, (z p) ^ 4) = ∑ p ∈ s, (z p) ^ 1 := by
    have h := hper 1
    simpa using h
  have h5 : (∑ p ∈ s, (z p) ^ 5) = ∑ p ∈ s, (z p) ^ 2 := by
    have h := hper 2
    simpa using h
  have h2conj : (∑ p ∈ s, (z p) ^ 2) =
      (starRingEnd ℂ) (∑ p ∈ s, (z p) ^ 1) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [pow_one, conj_eq_sq_of_pow_three225 (hz p hp)]
  have h2n : ‖∑ p ∈ s, (z p) ^ 2‖ = ‖∑ p ∈ s, (z p) ^ 1‖ := by
    rw [h2conj, Complex.norm_conj]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, h4, h5, h2n]
  ring

/-- Trivial bound `‖Σ_{p∈s} z p‖ ≤ #s` when each `(z p)³ = 1` (Phase 225). -/
theorem norm_pow_one_sum_le_card225 {s : Finset ℕ} {z : ℕ → ℂ}
    (hz : ∀ p ∈ s, (z p) ^ 3 = 1) :
    ‖∑ p ∈ s, (z p) ^ 1‖ ≤ (s.card : ℝ) := by
  calc ‖∑ p ∈ s, (z p) ^ 1‖ ≤ ∑ p ∈ s, ‖(z p) ^ 1‖ := norm_sum_le s _
    _ = ∑ _p ∈ s, (1 : ℝ) :=
        Finset.sum_congr rfl (fun p hp => by
          rw [pow_one, norm_eq_one_of_pow_three225 (hz p hp)])
    _ = (s.card : ℝ) := by simp

/-- Per-term cube at `a = 4` for the Phase 169 value (Phase 225). -/
theorem powResidueVal169_four_cube225 {X : ℕ} {k : ℤ} {p : ℕ}
    (hp : p ∈ apFinset169 X 3 (E4' 3 k)) :
    (powResidueVal169 p 3 (4 : ℤ)) ^ 3 = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha : ((4 : ℤ) : ZMod p) ≠ 0 :=
    four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE
  exact (powResidueVal169_spec p 3 (4 : ℤ) (by norm_num) hpprime hdvd ha).2.2 rfl

/-- Per-term cube at `a = 4` for the canonical C220 value (Phase 225). -/
theorem powResidueValC220_four_cube225 {X : ℕ} {k : ℤ} {p : ℕ}
    (hp : p ∈ apFinset169 X 3 (E4' 3 k)) :
    (powResidueValC220 p 3 (4 : ℤ)) ^ 3 = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha : ((4 : ℤ) : ZMod p) ≠ 0 :=
    four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE
  exact (powResidueValC220_spec p 3 (4 : ℤ) (by norm_num) hpprime hdvd ha).2.2.1 rfl

/-- **`a = 4` part collapses to `(2/3)·‖S₁«4»‖` (Phase 225, proved):**
the exact Phase 169 four-term at `ℓ = 3`. -/
theorem threeFourTerm225_eq225 (X : ℕ) (k : ℤ) :
    threeFourTerm225 X k =
      (2 / 3 : ℝ) * ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ := by
  have hz : ∀ p ∈ apFinset169 X 3 (E4' 3 k),
      (powResidueVal169 p 3 (4 : ℤ)) ^ 3 = 1 :=
    fun p hp => powResidueVal169_four_cube225 hp
  unfold threeFourTerm225 kummerCharSum169
  rw [sum_norm_four_collapse225 hz]
  have hcoef : (2 * (3 : ℝ))⁻¹ * (4 : ℝ) = 2 / 3 := by norm_num
  rw [← mul_assoc, hcoef]

/-- Trivial `X/logX`-scale bound for the `a = 4` part (Phase 225). -/
theorem threeFourTerm225_le_card225 (X : ℕ) (k : ℤ) :
    threeFourTerm225 X k ≤
      (2 / 3 : ℝ) * ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
  rw [threeFourTerm225_eq225]
  have hz : ∀ p ∈ apFinset169 X 3 (E4' 3 k),
      (powResidueVal169 p 3 (4 : ℤ)) ^ 3 = 1 :=
    fun p hp => powResidueVal169_four_cube225 hp
  have h := norm_pow_one_sum_le_card225 hz
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-! ## 3. The canonical (repaired) `ℓ = 3` deviation

`threeDevC225` is the `kummerCharSumC220` analogue of `kummerDev172`
at `ℓ = 3`. It is the repaired form to which the Phase 223 reciprocity
packaging applies; it is not asserted equal to `kummerDev172` (see
header: the original norm integrand is choice-sensitive). -/

/-- **Canonical `a = 4` part at `ℓ = 3` (Phase 225):** the C220
analogue of `threeFourTerm225`. -/
noncomputable def threeFourTermC225 (X : ℕ) (k : ℤ) : ℝ :=
  (2 * (3 : ℝ))⁻¹ * (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
    ‖kummerCharSumC220 X 3 (4 : ℤ) (E4' 3 k) j‖)

/-- **Canonical `a = k` part at `ℓ = 3` (Phase 225).** -/
noncomputable def threeKTermC225 (X : ℕ) (k : ℤ) : ℝ :=
  (2 * (3 : ℝ))⁻¹ * (∑ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
    ‖kummerCharSumC220 X 3 k (Ek' 3 k) j‖)

/-- **Canonical `ℓ = 3` contribution (Phase 225):**
`threeFourTermC225 + threeKTermC225`. The target of
`threeTerm_reduced225`. -/
noncomputable def threeDevC225 (X : ℕ) (k : ℤ) : ℝ :=
  threeFourTermC225 X k + threeKTermC225 X k

/-- **Canonical `a = 4` part collapses to `(2/3)·‖S₁«4,C»‖` (Phase 225,
proved)** — same `z³ = 1` collapse, using the C220 spec clause at
`a = 4`. So the whole four-term at `ℓ = 3` is governed by the single
cubic character sum `S₁«4,C» = Σ_p z_p(4)`. -/
theorem threeFourTermC225_eq225 (X : ℕ) (k : ℤ) :
    threeFourTermC225 X k =
      (2 / 3 : ℝ) * ‖kummerCharSumC220 X 3 (4 : ℤ) (E4' 3 k) 1‖ := by
  have hz : ∀ p ∈ apFinset169 X 3 (E4' 3 k),
      (powResidueValC220 p 3 (4 : ℤ)) ^ 3 = 1 :=
    fun p hp => powResidueValC220_four_cube225 hp
  unfold threeFourTermC225 kummerCharSumC220
  rw [sum_norm_four_collapse225 hz]
  have hcoef : (2 * (3 : ℝ))⁻¹ * (4 : ℝ) = 2 / 3 := by norm_num
  rw [← mul_assoc, hcoef]

/-- Trivial bound for the canonical four-term (Phase 225). -/
theorem threeFourTermC225_le_card225 (X : ℕ) (k : ℤ) :
    threeFourTermC225 X k ≤
      (2 / 3 : ℝ) * ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
  rw [threeFourTermC225_eq225]
  have hz : ∀ p ∈ apFinset169 X 3 (E4' 3 k),
      (powResidueValC220 p 3 (4 : ℤ)) ^ 3 = 1 :=
    fun p hp => powResidueValC220_four_cube225 hp
  have h := norm_pow_one_sum_le_card225 hz
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-! ## 4. Scale audit (Tier C, proved analysis) -/

/-- **Scale equivalence (Phase 225, proved):**
`(2/3)·y ≤ C·u/v ↔ y ≤ (3C/2)·u/v`. Applied with `u/v = X/(logX)²`:
bounding a four-term by `C·X/(logX)²` is exactly bounding the single
cubic sum `‖S₁«4»‖` (or `|Re S₁«4»|` for the signed term) by
`(3C/2)·X/(logX)²`. -/
theorem twoThirds_mul_le_iff225 {y C u v : ℝ} :
    (2 / 3 : ℝ) * y ≤ C * u / v ↔ y ≤ (3 * C / 2) * u / v := by
  constructor <;> intro h
  · calc y = (3 / 2 : ℝ) * ((2 / 3) * y) := by ring
      _ ≤ (3 / 2 : ℝ) * (C * u / v) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (3 * C / 2) * u / v := by ring
  · calc (2 / 3 : ℝ) * y ≤ (2 / 3 : ℝ) * ((3 * C / 2) * u / v) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = C * u / v := by ring

/-- The `X/(logX)²` bound on the Phase 169 four-term is exactly the
`X/(logX)²` bound on `‖S₁«4»‖` (Phase 225). -/
theorem threeFourTerm225_le_iff_norm225 (X : ℕ) (k : ℤ) (C : ℝ) :
    threeFourTerm225 X k ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ↔
      ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ ≤
        (3 * C / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  rw [threeFourTerm225_eq225]
  exact twoThirds_mul_le_iff225

/-- The `X/(logX)²` bound on the canonical four-term is exactly the
`X/(logX)²` bound on `‖S₁«4,C»‖` (Phase 225). -/
theorem threeFourTermC225_le_iff_norm225 (X : ℕ) (k : ℤ) (C : ℝ) :
    threeFourTermC225 X k ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ↔
      ‖kummerCharSumC220 X 3 (4 : ℤ) (E4' 3 k) 1‖ ≤
        (3 * C / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  rw [threeFourTermC225_eq225]
  exact twoThirds_mul_le_iff225

/-- **Qualitative scale (Phase 225):** `X/(logX·√(logX))` times
`logX/X` is `1/√(logX) → 0`, i.e. the witness is `o(X/logX)`. -/
theorem tendsto_scaleWitness225 :
    Filter.Tendsto
      (fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) := by
  have hlogtop : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Filter.Tendsto
      (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hlogtop
  have hinv : Filter.Tendsto
      (fun X : ℕ => (Real.sqrt (Real.log (X : ℝ)))⁻¹) Filter.atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp hsqrt
    simpa only [Function.comp_def] using h
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with X hX3
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hspos : (0 : ℝ) < Real.sqrt (Real.log (X : ℝ)) :=
    Real.sqrt_pos.mpr hlogpos
  field_simp

/-- **Scale separation (Phase 225, proved):** `X/(logX·√(logX))` is
`o(X/logX)` (previous theorem) but not `O(X/(logX)²)`. Hence the
qualitative `Re S₁ = o(X/logX)` of Phase 220 is, as a scale class,
strictly weaker than the `O(X/(logX)²)` rate needed at `ℓ = 3`. -/
theorem scaleWitness_not_O225 :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) / (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  rintro ⟨C, hC, X₀, hbd⟩
  obtain ⟨X₁, hX₁⟩ := exists_forall_log_ge (C ^ 2 + 1)
  set X : ℕ := max (max X₀ X₁) 3 with hXdef
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX1 : X₁ ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX3 : 3 ≤ X := le_max_right _ _
  have hlog : C ^ 2 + 1 ≤ Real.log (X : ℝ) := hX₁ X hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith [sq_nonneg C]
  set s : ℝ := Real.sqrt (Real.log (X : ℝ)) with hsdef
  have hspos : (0 : ℝ) < s := Real.sqrt_pos.mpr hlogpos
  have hsqrtC : C < s := by
    rw [hsdef, Real.lt_sqrt hC.le]
    linarith
  have hCs : C * s < Real.log (X : ℝ) := by
    calc C * s < s * s := mul_lt_mul_of_pos_right hsqrtC hspos
      _ = s ^ 2 := by ring
      _ = Real.log (X : ℝ) := by rw [hsdef, Real.sq_sqrt hlogpos.le]
  have hkey : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 <
      (X : ℝ) / (Real.log (X : ℝ) * s) := by
    rw [div_lt_div_iff₀ (pow_pos hlogpos 2) (mul_pos hlogpos hspos)]
    calc (C * (X : ℝ)) * (Real.log (X : ℝ) * s)
        = ((X : ℝ) * Real.log (X : ℝ)) * (C * s) := by ring
      _ < ((X : ℝ) * Real.log (X : ℝ)) * Real.log (X : ℝ) :=
          mul_lt_mul_of_pos_left hCs (mul_pos hXpos hlogpos)
      _ = (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
  have hle := hbd X hX0
  rw [← hsdef] at hle
  linarith [hle, hkey]

/-! ## 5. Mod-6 Dirichlet part (qualitative, proved upstream) -/

/-- **Mod-6 AP density (Phase 225 restatement of Phase 170, proved):**
`#AP₆ · logX/X → 1/2` from Mathlib's PNT-AP over `ℚ` (the Dirichlet
part at `ℓ = 3`). No rate is available in Mathlib. -/
theorem apThree_tendsto225 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 2)) :=
  tendsto_apFinset169_three170 hk

/-- **Mod-6 AP lower bound (Phase 225 restatement of Phase 170).** -/
theorem apThree_card_lower225 {k : ℤ} (hk : k ≠ 0) :
    ∃ X₁ : ℕ, ∀ X ≥ X₁,
      (1 / 2 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) :=
  apFinset169_three_card_lower170 hk

/-- **Relative-rate audit (Phase 225, proved algebra):** an
`O(X/(logX)²)` bound on `‖S₁«4,C»‖` is a bound
`‖S₁«4,C»‖ ≤ ((100C/49)/logX)·#AP` eventually, i.e. relative
cancellation at rate `O(1/logX)` against the AP main term
`#AP ~ X/(2logX)` (using the proved `(49/100)·X/logX ≤ #AP`). -/
theorem norm_S1C_relative_audit225 {k : ℤ} (hk : k ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ‖kummerCharSumC220 X 3 (4 : ℤ) (E4' 3 k) 1‖ ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ‖kummerCharSumC220 X 3 (4 : ℤ) (E4' 3 k) 1‖ ≤
        ((100 * C / 49) / Real.log (X : ℝ)) *
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
  obtain ⟨X0, hb⟩ := hbound
  obtain ⟨X1, hAP⟩ := apFinset169_three_card_lower170 hk
  refine ⟨max X0 (max X1 3), fun X hX => ?_⟩
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : X1 ≤ X :=
    le_trans (le_max_left X1 3) (le_trans (le_max_right X0 (max X1 3)) hX)
  have hX3 : 3 ≤ X :=
    le_trans (le_max_right X1 3) (le_trans (le_max_right X0 (max X1 3)) hX)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by
    have h1 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have h2 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    exact Real.log_pos h2
  have h49 : (49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
    have h := hAP X hX1
    have he : (1 / 2 - 1 / 100 : ℝ) = 49 / 100 := by norm_num
    rwa [he] at h
  have hcoeffnn : (0 : ℝ) ≤ (100 * C / 49) / Real.log (X : ℝ) :=
    div_nonneg (by linarith) hlogpos.le
  have hstep : ((100 * C / 49) / Real.log (X : ℝ)) *
        ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ≤
      ((100 * C / 49) / Real.log (X : ℝ)) *
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) :=
    mul_le_mul_of_nonneg_left h49 hcoeffnn
  have heq : ((100 * C / 49) / Real.log (X : ℝ)) *
        ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) =
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    field_simp
  rw [heq] at hstep
  exact le_trans (hb X hX0) hstep

/-! ## 6. Eisenstein identification of the residue count (Tier A conditional) -/

/-- The Phase 220 and Phase 223 cubic-residue predicates at `2` coincide
(Phase 225, definitional). -/
theorem cubicResidueTwo220_iff223225 (p : ℕ) :
    cubicResidueTwo220 p ↔ cubicResidueTwo223 p :=
  Iff.rfl

/-- For `p` in the mod-6 AP finset, `6 ∣ p − 1` (Phase 225). -/
theorem six_dvd_of_mem_apThree225 {X : ℕ} {k : ℤ} {p : ℕ}
    (hp : p ∈ apFinset169 X 3 (E4' 3 k)) : 6 ∣ p - 1 := by
  obtain ⟨-, -, -, -, hdvd⟩ := mem_apFinset169.mp hp
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨c, by omega⟩

/-- **Residue count = primary-representative count (Phase 225, proved
conditional on `CubicReciprocityHyp224`):** under cubic reciprocity,
the cubic-residue AP finset at `ℓ = 3` is exactly the finset of AP
primes with a primary Eisenstein representative `p = N(a,b)`,
`a ≡ 2 (mod 3)`, `6 ∣ b`. -/
theorem cubicResidueAPFinset225_eq_primary225
    (hrec : CubicReciprocityHyp224) (X : ℕ) (k : ℤ) :
    cubicResidueAPFinset220 X k =
      (apFinset169 X 3 (E4' 3 k)).filter
        (fun p => primaryEisensteinRep224 p) := by
  unfold cubicResidueAPFinset220
  apply Finset.filter_congr
  intro p hp
  obtain ⟨-, -, hpprime, -, -⟩ := mem_apFinset169.mp hp
  rw [cubicResidueTwo220_iff223225]
  exact hrec p hpprime (six_dvd_of_mem_apThree225 hp)

/-- **Residue count = `x²+27y²` count (Phase 225, proved conditional
on `CubicReciprocityHyp224`):** the cubic-residue AP finset is exactly
the AP primes represented by `x² + 27y²` (Phase 224's proved
primary/norm translation). Counting such primes with an
`X/(logX)²` rate is the Hecke PIT input of §8. -/
theorem cubicResidueAPFinset225_eq_represented225
    (hrec : CubicReciprocityHyp224) (X : ℕ) (k : ℤ) :
    cubicResidueAPFinset220 X k =
      (apFinset169 X 3 (E4' 3 k)).filter
        (fun p => representedByCubicForm223 p) := by
  unfold cubicResidueAPFinset220
  apply Finset.filter_congr
  intro p hp
  obtain ⟨-, -, hpprime, -, -⟩ := mem_apFinset169.mp hp
  rw [cubicResidueTwo220_iff223225]
  exact (hrec p hpprime (six_dvd_of_mem_apThree225 hp)).trans
    (representedByCubicForm223_iff_primary224 hpprime
      (six_dvd_of_mem_apThree225 hp)).symm

/-- **Qualitative primary-count density (Phase 225, conditional on
`CubicReciprocityHyp224`):** the primary-representative AP count has
`logX/X`-scale limit `1/6` (Phase 220's fixed-field PIT density,
transported along the conditional identification). No rate. -/
theorem tendsto_cubicResiduePrimary225 {k : ℤ} (hk : k ≠ 0)
    (hrec : CubicReciprocityHyp224) :
    Filter.Tendsto
      (fun X : ℕ => (((apFinset169 X 3 (E4' 3 k)).filter
          (fun p => primaryEisensteinRep224 p)).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) := by
  refine (tendsto_cubicResidueAP220 hk).congr (fun X => ?_)
  rw [cubicResidueAPFinset225_eq_primary225 hrec X k]

/-! ## 7. Signed four-term and count rates (Tier A conditional) -/

/-- **Signed `a = 4` deviation at `ℓ = 3` (Phase 225):**
`|#cubicResidueAP − #AP/3|`, the repaired (choice-free) four-term:
by Phase 220 it is `(2/3)·|Re S₁«4»|`. -/
noncomputable def threeSignedFour225 (X : ℕ) (k : ℤ) : ℝ :=
  |((cubicResidueAPFinset220 X k).card : ℝ) -
    ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3|

/-- **Signed four-term = `(2/3)·|Re S₁«4»|` (Phase 225, proved):**
from Phase 220's real-part expansion
(`elemSplit_M4_three_real220`) and the residue/split identification. -/
theorem threeSignedFour225_eq_re225 {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    threeSignedFour225 X k =
      (2 / 3 : ℝ) * |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re| := by
  unfold threeSignedFour225
  rw [cubicResidueAPFinset220_eq hk X, elemSplit_M4_three_real220 hk X]
  have he : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3 +
        (2 / 3) * (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re -
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3 =
      (2 / 3) * (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re := by ring
  rw [he, abs_mul]
  norm_num

/-- The `X/(logX)²` bound on the signed four-term is exactly the
`X/(logX)²` bound on `|Re S₁«4»|` (Phase 225). -/
theorem threeSignedFour225_le_iff_re225 {k : ℤ} (hk : k ≠ 0) (X : ℕ) (C : ℝ) :
    threeSignedFour225 X k ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ↔
      |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re| ≤
        (3 * C / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  rw [threeSignedFour225_eq_re225 hk X]
  exact twoThirds_mul_le_iff225

/-- **AP count with rate (Phase 225; OPEN, named):**
`#AP₆ = X/(2logX) + O(X/(logX)²)`. The mod-6 part is Dirichlet over
`ℚ`; Mathlib's PNT-AP in the tree is qualitative, so this rate
(equivalently a quantitative PNT rate at the `ψ`-level) is not
available. -/
def APCountRate225 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
        (1 / 2 : ℝ) * (X : ℝ) / Real.log (X : ℝ)| ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Cubic-residue count with rate (Phase 225; OPEN, named):**
`#res = X/(6logX) + O(X/(logX)²)`. Under `CubicReciprocityHyp224`
this is the count of AP primes `p = x²+27y²` (primary representatives)
with rate — i.e. Hecke PIT with rate over `ℚ(ω)` for the form
character, in its signed (real-part) form. -/
def CubicCountRate225 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |((cubicResidueAPFinset220 X k).card : ℝ) -
        (1 / 6 : ℝ) * (X : ℝ) / Real.log (X : ℝ)| ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Signed term from count rates (Phase 225, proved conditional):**
the two `X/(logX)²` count rates imply
`threeSignedFour225 X k = O(X/(logX)²)`, by the triangle inequality
`|R − A/3| ≤ |R − X/(6logX)| + (1/3)|A − X/(2logX)|`. -/
theorem threeSignedFour225_le_of_countRates225 {k : ℤ}
    (hAP : APCountRate225 k) (hC : CubicCountRate225 k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      threeSignedFour225 X k ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨Cc, hCc, Xc, hCb⟩ := hC
  obtain ⟨Ca, hCa, Xa, hAb⟩ := hAP
  refine ⟨Cc + Ca / 3, by linarith, max (max Xc Xa) 3, fun X hX => ?_⟩
  have hXc : Xc ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hXa : Xa ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hR := hCb X hXc
  have hA := hAb X hXa
  unfold threeSignedFour225
  have heq : ((cubicResidueAPFinset220 X k).card : ℝ) -
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3 =
      (((cubicResidueAPFinset220 X k).card : ℝ) -
        (1 / 6 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) -
      (1 / 3) * (((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
        (1 / 2 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) := by ring
  rw [heq]
  calc |(((cubicResidueAPFinset220 X k).card : ℝ) -
          (1 / 6 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) -
        (1 / 3) * (((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
          (1 / 2 : ℝ) * (X : ℝ) / Real.log (X : ℝ))|
      ≤ |((cubicResidueAPFinset220 X k).card : ℝ) -
          (1 / 6 : ℝ) * (X : ℝ) / Real.log (X : ℝ)| +
        |(1 / 3 : ℝ) * (((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
          (1 / 2 : ℝ) * (X : ℝ) / Real.log (X : ℝ))| := abs_sub _ _
    _ = |((cubicResidueAPFinset220 X k).card : ℝ) -
          (1 / 6 : ℝ) * (X : ℝ) / Real.log (X : ℝ)| +
        (1 / 3) * |((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
          (1 / 2 : ℝ) * (X : ℝ) / Real.log (X : ℝ)| := by
        rw [abs_mul]
        norm_num
    _ ≤ Cc * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        (1 / 3) * (Ca * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
        add_le_add hR (mul_le_mul_of_nonneg_left hA (by norm_num))
    _ = (Cc + Ca / 3) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-! ## 8. Hecke form at `ℓ = 3` and the main reduction (Tier A conditional) -/

/-- **Hecke sum at `ℓ = 3` (Phase 225):** the Phase 223 attach-sum
`Σ_p (supplementary223 p a · χ(𝔭_p)²)^j` over the AP finset, for a
Hecke character `χ` of `ℚ(ζ₃) = ℚ(ω)` and chosen places `vchoice`
above each `p`. -/
noncomputable def heckeSum225 (X : ℕ) (a : ℤ) (E : Finset ℕ)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
      (CyclotomicField 3 ℚ))
    (vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)))
    (j : ℕ) : ℂ :=
  ∑ x ∈ (apFinset169 X 3 E).attach,
    (supplementary223 x.1 a * (χ.localValue (vchoice x.1 x.2)) ^ 2) ^ j

/-- **Supplementary factor at `a = 4` is `1` (Phase 225, proved):**
`4` is a square mod `p`, so `(4/p) = 1` whenever `(4 : ZMod p) ≠ 0`.
Hence the `a = 4` Hecke sum is the pure cubic-character sum
`Σ_p (χ(𝔭_p)²)^j` (next theorem). -/
theorem supplementary223_four225 {p : ℕ} (ha : (((4 : ℤ)) : ZMod p) ≠ 0) :
    supplementary223 p 4 = 1 := by
  unfold supplementary223
  have hsq : IsSquare (((4 : ℤ)) : ZMod p) := ⟨2, by push_cast; norm_num⟩
  rw [(quadVal220_eq_one_iff ha).mpr hsq]
  norm_num

/-- **Pure cubic Hecke sum at `a = 4` (Phase 225, proved):** the
supplementary factor drops out. -/
theorem heckeSum225_four_simp225 {X : ℕ} {E : Finset ℕ}
    {χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
      (CyclotomicField 3 ℚ)}
    {vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ))}
    (haE : ∀ p ∈ apFinset169 X 3 E, (((4 : ℤ)) : ZMod p) ≠ 0) (j : ℕ) :
    heckeSum225 X 4 E χ vchoice j =
      ∑ x ∈ (apFinset169 X 3 E).attach,
        ((χ.localValue (vchoice x.1 x.2)) ^ 2) ^ j := by
  unfold heckeSum225
  apply Finset.sum_congr rfl
  intro x _
  rw [supplementary223_four225 (haE x.1 x.2), one_mul]

/-- **Hecke sum = canonical Kummer sum under coherence (Phase 225,
proved):** if `vchoice` satisfies the reciprocity coherence identity
`(powResidueValC220 p 3 a)² = χ(𝔭_p)` at every AP prime, then the
Hecke sum equals `kummerCharSumC220 X 3 a E j` termwise, by the proved
CRT decomposition (`powResidueValC220_eq_supplementary_mul223` at
`ℓ = 3`, exponent `(3+1)/2 = 2`). -/
theorem heckeSum225_eq_kummerC225 {X : ℕ} {a : ℤ} {E : Finset ℕ}
    {χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
      (CyclotomicField 3 ℚ)}
    {vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ))}
    (haE : ∀ p ∈ apFinset169 X 3 E, (a : ZMod p) ≠ 0)
    (hcoh : ∀ p (hp : p ∈ apFinset169 X 3 E),
      (powResidueValC220 p 3 a) ^ 2 = χ.localValue (vchoice p hp)) (j : ℕ) :
    heckeSum225 X a E χ vchoice j = kummerCharSumC220 X 3 a E j := by
  unfold heckeSum225
  calc (∑ x ∈ (apFinset169 X 3 E).attach,
        (supplementary223 x.1 a * (χ.localValue (vchoice x.1 x.2)) ^ 2) ^ j)
      = ∑ x ∈ (apFinset169 X 3 E).attach,
          (powResidueValC220 x.1 3 a) ^ j := by
        apply Finset.sum_congr rfl
        intro x _
        obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp x.2
        have hdecomp := powResidueValC220_eq_supplementary_mul223 (p := x.1)
          (ℓ := 3) (a := a) (by norm_num) hpprime hdvd (haE x.1 x.2) ⟨1, rfl⟩
        rw [show ((3 + 1) / 2 : ℕ) = 2 from rfl] at hdecomp
        rw [hdecomp, hcoh x.1 x.2]
    _ = kummerCharSumC220 X 3 a E j := by
        unfold kummerCharSumC220
        exact Finset.sum_attach (apFinset169 X 3 E)
          (fun p => (powResidueValC220 p 3 a) ^ j)

/-- **Existence of the Hecke choice (Phase 225, proved conditional on
`KummerReciprocityHyp223RC 3 a`):** one fixed Hecke character `χ` of
`ℚ(ω)` (satisfying `KummerReciprocity223 3 a χ`: conductor supported
above `3a`) and, for each AP prime `p`, a place `𝔭_p` above `p` with
`absNorm = p`, unramified for `χ`, and the coherence identity
`z_p(a)² = χ(𝔭_p)`. This is the Phase 223 reciprocity input packaged
for use in `threeTerm_reduced225`. -/
theorem exists_heckeChoice225 {a : ℤ} {X : ℕ} {E : Finset ℕ}
    (haE : ∀ p ∈ apFinset169 X 3 E, (a : ZMod p) ≠ 0)
    (hrec : KummerReciprocityHyp223RC 3 a) :
    ∃ χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
        (CyclotomicField 3 ℚ),
      ∃ vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
          IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)),
        KummerReciprocity223 3 a χ ∧
        ∀ p (hp : p ∈ apFinset169 X 3 E),
          Ideal.absNorm (vchoice p hp).asIdeal = p ∧
            (vchoice p hp).asIdeal ∣
              Ideal.span {(p : 𝓞 (CyclotomicField 3 ℚ))} ∧
            χ.IsUnramifiedAt (vchoice p hp) ∧
            (powResidueValC220 p 3 a) ^ 2 =
              χ.localValue (vchoice p hp) := by
  obtain ⟨χ, hχcond, hχid⟩ := hrec
  have hex : ∀ p : ℕ, ∀ _hp : p ∈ apFinset169 X 3 E,
      ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)),
        Ideal.absNorm v.asIdeal = p ∧
          v.asIdeal ∣ Ideal.span {(p : 𝓞 (CyclotomicField 3 ℚ))} ∧
          χ.IsUnramifiedAt v ∧
          (powResidueValC220 p 3 a) ^ 2 = χ.localValue v := by
    intro p hp
    obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
    exact hχid p hpprime hdvd (haE p hp)
  choose vchoice hvchoice using hex
  exact ⟨χ, vchoice, ⟨hχcond, hχid⟩, fun p hp => hvchoice p hp⟩

/-- **Hecke PIT with rate at `ℓ = 3` (Phase 225; OPEN, named):** for
every reciprocal Hecke character `χ` of `ℚ(ω)` (satisfying
`KummerReciprocity223 3 a χ`) and every coherent place choice
(norm `p` above `p`, unramified, `z_p(a)² = χ(𝔭_p)`), both Hecke norm
sums `Σ_{j∈{1,2,4,5}} ‖Σ_p (supp·χ²)^j‖` and
`Σ_{j∈{1,2,3,4,5}} ‖Σ_p (supp·χ²)^j‖` are `O(X/(logX)²)`. This is the
prime ideal theorem with rate for the nontrivial ray-class (form)
character over `ℚ(ω)` transported through reciprocity; Mathlib has
no Hecke PIT (only the `HeckeCharacter` definition), and the
character must be nontrivial (for the trivial character the sums are
`~ #AP`), which is enforced here by restricting to reciprocal `χ`
with coherence. -/
def HeckeThreeRate225 (a : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ E : Finset ℕ,
    ∀ χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
        (CyclotomicField 3 ℚ),
    ∀ vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
        IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)),
    KummerReciprocity223 3 a χ →
    (∀ p (hp : p ∈ apFinset169 X 3 E),
      Ideal.absNorm (vchoice p hp).asIdeal = p ∧
        (vchoice p hp).asIdeal ∣
          Ideal.span {(p : 𝓞 (CyclotomicField 3 ℚ))} ∧
        χ.IsUnramifiedAt (vchoice p hp) ∧
        (powResidueValC220 p 3 a) ^ 2 =
          χ.localValue (vchoice p hp)) →
    (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
        ‖heckeSum225 X a E χ vchoice j‖) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ∧
    (∑ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        ‖heckeSum225 X a E χ vchoice j‖) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Canonical `a = 4` term from the Hecke rate (Phase 225, proved
conditional):** under `KummerReciprocityHyp223RC 3 4` and
`HeckeThreeRate225 4`, `threeFourTermC225 X k = O(X/(logX)²)`. -/
theorem threeFourTermC225_le225 {k : ℤ}
    (hrec : KummerReciprocityHyp223RC 3 4) (hH : HeckeThreeRate225 4) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      threeFourTermC225 X k ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, X₀, hHbd⟩ := hH
  refine ⟨C / 6, by linarith, X₀, fun X hX => ?_⟩
  have haE : ∀ p ∈ apFinset169 X 3 (E4' 3 k), (((4 : ℤ)) : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE
  obtain ⟨χ, vchoice, hχrec, hprops⟩ := exists_heckeChoice225 haE hrec
  have hcoh : ∀ p (hp : p ∈ apFinset169 X 3 (E4' 3 k)),
      (powResidueValC220 p 3 (4 : ℤ)) ^ 2 =
        χ.localValue (vchoice p hp) :=
    fun p hp => (hprops p hp).2.2.2
  have hrate := (hHbd X hX (E4' 3 k) χ vchoice hχrec hprops).1
  have hsumEq : (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
        ‖kummerCharSumC220 X 3 (4 : ℤ) (E4' 3 k) j‖) =
      ∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
        ‖heckeSum225 X 4 (E4' 3 k) χ vchoice j‖ :=
    Finset.sum_congr rfl (fun j _ => by
      rw [heckeSum225_eq_kummerC225 haE hcoh j])
  unfold threeFourTermC225
  rw [hsumEq]
  calc (2 * (3 : ℝ))⁻¹ * (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
        ‖heckeSum225 X 4 (E4' 3 k) χ vchoice j‖)
      ≤ (2 * (3 : ℝ))⁻¹ * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = (C / 6) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Canonical `a = k` term from the Hecke rate (Phase 225, proved
conditional):** under `KummerReciprocityHyp223RC 3 k` and
`HeckeThreeRate225 k` (for `k ≠ 0`), `threeKTermC225 X k =
O(X/(logX)²)`. Here the supplementary factor `(k/p)` is retained in
the Hecke sum; it is the Dirichlet/Kronecker part over `ℚ`. -/
theorem threeKTermC225_le225 {k : ℤ} (hk : k ≠ 0)
    (hrec : KummerReciprocityHyp223RC 3 k) (hH : HeckeThreeRate225 k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      threeKTermC225 X k ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, X₀, hHbd⟩ := hH
  refine ⟨C / 6, by linarith, X₀, fun X hX => ?_⟩
  have haE : ∀ p ∈ apFinset169 X 3 (Ek' 3 k), (k : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact k_intCast_ne_zero_of_not_mem_Ek' (by norm_num) hk hpprime hpE
  obtain ⟨χ, vchoice, hχrec, hprops⟩ := exists_heckeChoice225 haE hrec
  have hcoh : ∀ p (hp : p ∈ apFinset169 X 3 (Ek' 3 k)),
      (powResidueValC220 p 3 k) ^ 2 =
        χ.localValue (vchoice p hp) :=
    fun p hp => (hprops p hp).2.2.2
  have hrate := (hHbd X hX (Ek' 3 k) χ vchoice hχrec hprops).2
  have hsumEq : (∑ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        ‖kummerCharSumC220 X 3 k (Ek' 3 k) j‖) =
      ∑ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        ‖heckeSum225 X k (Ek' 3 k) χ vchoice j‖ :=
    Finset.sum_congr rfl (fun j _ => by
      rw [heckeSum225_eq_kummerC225 haE hcoh j])
  unfold threeKTermC225
  rw [hsumEq]
  calc (2 * (3 : ℝ))⁻¹ * (∑ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        ‖heckeSum225 X k (Ek' 3 k) χ vchoice j‖)
      ≤ (2 * (3 : ℝ))⁻¹ * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = (C / 6) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **`threeTerm_reduced225` (Phase 225, main theorem; Tier A
conditional):** the canonical (repaired) `ℓ = 3` Kummer contribution
`threeDevC225 X k` is `O(X/(logX)²)` — under the four named open
inputs `KummerReciprocityHyp223RC 3 4`, `KummerReciprocityHyp223RC 3 k`
(cubic reciprocity/coherence over `ℚ(ω)`, Phase 223) and
`HeckeThreeRate225 4`, `HeckeThreeRate225 k` (Hecke PIT with rate over
`ℚ(ω)` for the reciprocal form characters, Phase 225 §8). The proof
is the exact-term form of §3 plus the two factor reductions; no
further analytic or algebraic step is hidden. This is one fixed
level (`ℓ = 3`) of the Kummer remainder, in its canonical repaired
form; the original Phase 169 norm integrand is choice-sensitive and
is not bounded here (see header). -/
theorem threeTerm_reduced225 {k : ℤ} (hk : k ≠ 0)
    (hrec4 : KummerReciprocityHyp223RC 3 4)
    (hreck : KummerReciprocityHyp223RC 3 k)
    (hH4 : HeckeThreeRate225 4) (hHk : HeckeThreeRate225 k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      threeDevC225 X k ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C4, hC4, X4, h4⟩ := threeFourTermC225_le225 hrec4 hH4
  obtain ⟨Ck, hCk, Xk, hkbd⟩ := threeKTermC225_le225 hk hreck hHk
  refine ⟨C4 + Ck, by linarith, max X4 Xk, fun X hX => ?_⟩
  have hX4 : X4 ≤ X := le_trans (le_max_left _ _) hX
  have hXk : Xk ≤ X := le_trans (le_max_right _ _) hX
  unfold threeDevC225
  calc threeFourTermC225 X k + threeKTermC225 X k
      ≤ C4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          Ck * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (h4 X hX4) (hkbd X hXk)
    _ = (C4 + Ck) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

end ProofGen.Erdos479
