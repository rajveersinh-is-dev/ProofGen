module

public import ProofGen.Erdos479.Phase222ChiSq
public import ProofGen.Erdos479.Phase221SignedCollapse

/-!
# Erdős Problem 479: Phase 225 — Repair of the `a = 4` `χ²` target

Phase 224's truth gate (`research/phase224/computational/TRUTH_GATE.md`
§2) shows the `a = 4` conjunct of `OffDiagChiSqHyp222` /
`DyadicChiSqHyp221` is **structurally false as stated**: for `a = 4`
every value satisfies `z_p^ℓ = 1`, so only the `ℓ` classes in `μ_ℓ`
are populated.  Against the `μ_{2ℓ}` mean `N/(2ℓ)` this forces

```
chiSq221^{(4)} ≥ N²/(2ℓ)        (the principal j = ℓ term, S_ℓ = N),
```

which already exceeds the `X^{3/2}/(log X)^6` scale by `≍ √X (log X)^4`.
The flaw is charging the principal exponent `j = ℓ` — excluded from
the Phase 220 signed split for `a = 4` — against the `μ_{2ℓ}` mean
instead of the `μ_ℓ` mean.

## The repair (this file)

* **`chiSqFourRepaired225`**: the normalised repaired statistic
  `(2ℓ)⁻¹∑_{j≠0,ℓ}‖S_j^{(4)}‖²` (the `j = ℓ` term deleted; the
  `a = k` family keeps `j ≠ 0`, since there `S_ℓ ≠ N` in general).
  `chiSqRepaired225 X ℓ k` is the combined per-level repaired object
  (repaired `a = 4` piece plus the unchanged `a = k` piece).
* **Exact identities** (Tier A): the repaired Parseval identity
  `∑_{j≠0,ℓ}‖S_j^{(4)}‖² = (2ℓ)·chiSq221^{(4)} − N²`, i.e.
  `chiSqFourRepaired225 = chiSq221^{(4)} − N²/(2ℓ)`, and the centred
  `μ_ℓ` form `chiSqFourRepaired225 = ∑_{v∈μ_ℓ}(N_v − N/ℓ)²` — the
  equidistribution-inside-`μ_ℓ` statistic, whose structural floor is
  `0`.  Corollary: the truth-gate floor `chiSq221^{(4)} ≥ N²/(2ℓ)`.
* **Tight named hypothesis** (Tier A): `OffDiagChiSqRepairedHyp225 k`
  bounds the summed repaired off-diagonal parts at the *same* scale
  `C·X√X/(log X)^6` as `OffDiagChiSqHyp222`, but for the repaired
  statistics.  Modulo the proved diagonal (Phase 222,
  `diagSum_eventually_le222`, whose repaired diagonal is `≤` the
  original), it gives the summed repaired `χ²` bound, and
  `kummerSignedRemainder_of_repaired225` proves
  `OffDiagChiSqRepairedHyp225 k → KummerSignedRemainder220 k`
  (`k ≠ 0`) by Cauchy–Schwarz in `j` (against the repaired sums) and
  in `ℓ` (`dyadic_arith221`).  So the repair is exactly as strong as
  needed downstream — not merely cosmetic.  The signed cross-check is
  `signedSumFour_collapsed221SC` (Phase 221): the same index set
  `j ≠ 0, ℓ` has signed sum `2∑_{1≤j<ℓ}S_j` with
  `ℓ⁻¹∑_{j<ℓ}S_j = N₁ − N/ℓ`.

`OffDiagChiSqRepairedHyp225`, `KummerSignedRemainder220` and Erdős 479
remain **open**; no infinitude is claimed.  (For `a = k` nothing is
repaired: the truth gate's `a = k` cell stays undecidable/implausible
at feasible `X`; only the labelling-independent `a = 4` floor is
removed here.)
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Roots-of-unity finsets at `ℓ` versus `2ℓ` -/

/-- Membership in `rootsOfUnityFinset221 m` gives the `m`-th power
equation (the reverse inclusion is `mem_rootsOfUnityFinset221`). -/
theorem pow_eq_one_of_mem_roots225 {m : ℕ} (hm : m ≠ 0) {v : ℂ}
    (hv : v ∈ rootsOfUnityFinset221 m) : v ^ m = 1 := by
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hv
  have hprim : (primRoot221 m) ^ m = 1 :=
    (primRoot221_isPrimitive hm).pow_eq_one_iff_dvd m |>.mpr dvd_rfl
  rw [← pow_mul, mul_comm t m, pow_mul, hprim, one_pow]

/-- `μ_ℓ ⊆ μ_{2ℓ}` as finsets of roots of unity. -/
theorem rootsOfUnityFinset221_subset_two_mul225 {ℓ : ℕ} (hℓ : 0 < ℓ) :
    rootsOfUnityFinset221 ℓ ⊆ rootsOfUnityFinset221 (2 * ℓ) := by
  intro v hv
  apply mem_rootsOfUnityFinset221 (by omega : 2 * ℓ ≠ 0)
  have hvℓ : v ^ ℓ = 1 := pow_eq_one_of_mem_roots225 (by omega) hv
  calc v ^ (2 * ℓ) = (v ^ ℓ) ^ 2 := by rw [← pow_mul]; ring_nf
    _ = 1 := by rw [hvℓ, one_pow]

/-- If every value on the AP finset is an `ℓ`-th root of unity, the
classes in `μ_{2ℓ} \ μ_ℓ` are empty: `N_v = 0` there. -/
theorem residueCount221_eq_zero_of_not_mem225 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ℓ = 1)
    {v : ℂ} (_hv : v ∈ rootsOfUnityFinset221 (2 * ℓ))
    (hvm : v ∉ rootsOfUnityFinset221 ℓ) :
    residueCount221 z X ℓ a E v = 0 := by
  unfold residueCount221
  rw [Finset.filter_false_of_mem (s := apFinset169 X ℓ E)
    (p := fun p => z p ℓ a = v) ?_]
  · simp
  · intro p hp heq
    apply hvm
    apply mem_rootsOfUnityFinset221 (by omega : ℓ ≠ 0)
    rw [← heq]
    exact hzℓ p hp

/-! ## The repaired objects -/

/-- **Repaired `a = 4` `χ²` statistic (Phase 225):**
`(2ℓ)⁻¹∑_{j≠0,ℓ}‖S_j^{(4)}‖²` for a general family `z`, where the
principal exponent `j = ℓ` (with `S_ℓ = N` for `a = 4`) is deleted.
Normalised by `(2ℓ)⁻¹` exactly as `chiSq221` is the normalisation of
`∑_{j≠0}‖S_j‖²`; by `chiSqFourRepaired225_eq_muL225` below this is
`∑_{v∈μ_ℓ}(N_v − N/ℓ)²`. -/
noncomputable def chiSqFourRepaired225 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ)
    (E : Finset ℕ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ *
    ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
      ‖kummerCharSumZ220 z X ℓ (4 : ℤ) E j‖ ^ 2

/-- **Combined repaired `χ²` object at level `ℓ` (Phase 225):** the
repaired `a = 4` piece (`j ≠ 0, ℓ`, on `E4' ℓ k`) plus the unchanged
`a = k` piece (`j ≠ 0`, on `Ek' ℓ k`), both for
`powResidueVal169`. -/
noncomputable def chiSqRepaired225 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ *
    ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
      ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 +
  (2 * (ℓ : ℝ))⁻¹ *
    ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
      ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2

/-- **Repaired diagonal for `a = 4` (Phase 225):** the `p = p'`
contribution to `chiSqFourRepaired225`: `2ℓ − 2` exponents
(`j ≠ 0, ℓ`) each contributing `1` per prime, normalised:
`((2ℓ−2)/(2ℓ))·N_ℓ`.  This is `≤ diagChiSq222` (Phase 222). -/
noncomputable def diagChiSqFourRepaired225 (X ℓ : ℕ) (E : Finset ℕ) : ℝ :=
  ((2 * (ℓ : ℝ) - 2) / (2 * (ℓ : ℝ))) *
    ((apFinset169 X ℓ E).card : ℝ)

/-- **Repaired off-diagonal part for `a = 4` (Phase 225):**
`chiSqFourRepaired225 − diagChiSqFourRepaired225`. -/
noncomputable def offDiagChiSqFourRepaired225 (z : ℕ → ℕ → ℤ → ℂ)
    (X ℓ : ℕ) (E : Finset ℕ) : ℝ :=
  chiSqFourRepaired225 z X ℓ E - diagChiSqFourRepaired225 X ℓ E

/-- **Repaired off-diagonal part for `a = k` (Phase 225):** the `a = k`
statistic is unchanged by the repair, so this is Phase 222's
`offDiagChiSq222` verbatim (proved below by `rfl`). -/
noncomputable def offDiagChiSqRepairedK225 (z : ℕ → ℕ → ℤ → ℂ)
    (X ℓ : ℕ) (k : ℤ) (E : Finset ℕ) : ℝ :=
  chiSq221 z X ℓ k E - diagChiSq222 X ℓ E

/-- The repaired `a = k` off-diagonal part is the original one. -/
theorem offDiagChiSqRepairedK225_eq222 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ)
    (k : ℤ) (E : Finset ℕ) :
    offDiagChiSqRepairedK225 z X ℓ k E = offDiagChiSq222 z X ℓ k E := rfl

/-- The repaired `a = 4` statistic is nonnegative (a `(2ℓ)⁻¹`-multiple
of a sum of squares). -/
theorem chiSqFourRepaired225_nonneg225 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ)
    (E : Finset ℕ) : 0 ≤ chiSqFourRepaired225 z X ℓ E := by
  unfold chiSqFourRepaired225
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => sq_nonneg _)

/-! ## The repaired Parseval identity -/

/-- The `j = ℓ` Kummer sum for a family with `(z p ℓ a)^ℓ = 1` on the
AP finset is the AP count `N` (the `a = 4` principal term). -/
theorem kummerCharSumZ220_at_ell_eq_card225 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ℓ = 1) :
    kummerCharSumZ220 z X ℓ a E ℓ = ((apFinset169 X ℓ E).card : ℂ) := by
  unfold kummerCharSumZ220
  calc (∑ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ℓ)
      = ∑ _p ∈ apFinset169 X ℓ E, (1 : ℂ) :=
        Finset.sum_congr rfl fun p hp => hzℓ p hp
    _ = ((apFinset169 X ℓ E).card : ℂ) := by simp

/-- **Repaired Parseval split (generic; mirror of
`parseval_signed221` with `j = ℓ` also removed):**
`∑_{j≠0,ℓ}‖S_j‖² = (2ℓ)·chiSq221 − ‖S_ℓ‖²`. -/
theorem sum_norm_erase_zero_erase_ell225 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * chiSq221 z X ℓ a E -
        ‖kummerCharSumZ220 z X ℓ a E ℓ‖ ^ 2 := by
  have hmem : ℓ ∈ (Finset.range (2 * ℓ)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hsplit := Finset.add_sum_erase ((Finset.range (2 * ℓ)).erase 0)
    (fun j => ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) hmem
  have hparse : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * chiSq221 z X ℓ a E := by
    unfold chiSq221
    exact parseval_signed221 hℓ hz
  linarith [hsplit, hparse]

/-- **Principal-term evaluation for `a = 4`:** `‖S_ℓ‖² = N²` when
`(z p ℓ 4)^ℓ = 1` on the AP finset. -/
theorem norm_kummerCharSumZ220_at_ell_sq225 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} {E : Finset ℕ}
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) :
    ‖kummerCharSumZ220 z X ℓ (4 : ℤ) E ℓ‖ ^ 2 =
      (((apFinset169 X ℓ E).card : ℝ)) ^ 2 := by
  rw [kummerCharSumZ220_at_ell_eq_card225 hzℓ]
  simp

/-- **Repaired Parseval identity for `a = 4` (raw form):**
`∑_{j≠0,ℓ}‖S_j^{(4)}‖² = (2ℓ)·chiSq221^{(4)} − N²`. -/
theorem sum_norm_four_repaired_eq225 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} (hℓ : 0 < ℓ) {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1)
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) :
    (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        ‖kummerCharSumZ220 z X ℓ (4 : ℤ) E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * chiSq221 z X ℓ (4 : ℤ) E -
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 := by
  rw [sum_norm_erase_zero_erase_ell225 hℓ hz,
    norm_kummerCharSumZ220_at_ell_sq225 hzℓ]

/-- **Repaired Parseval identity for `a = 4` (normalised form):**
`chiSqFourRepaired225 = chiSq221^{(4)} − N²/(2ℓ)`, i.e. deleting the
principal `j = ℓ` term removes exactly `N²/(2ℓ)` from `chiSq221`. -/
theorem chiSqFourRepaired225_eq225 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} (hℓ : 0 < ℓ) {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1)
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) :
    chiSqFourRepaired225 z X ℓ E =
      chiSq221 z X ℓ (4 : ℤ) E -
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (2 * (ℓ : ℝ)) := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold chiSqFourRepaired225
  rw [sum_norm_four_repaired_eq225 hℓ hz hzℓ]
  field_simp

/-- **Truth-gate floor (Phase 225 corollary):** for `a = 4`,
`chiSq221 ≥ N²/(2ℓ)` for every family with `z^ℓ = 1` on the AP
finset — the structural lower bound of `TRUTH_GATE.md` §2, forcing
the original `a = 4` target to fail at its stated scale.  The
repaired statistic subtracts exactly this forced term. -/
theorem card_sq_div_le_chiSq221_four225 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} (hℓ : 0 < ℓ) {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1)
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) :
    (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (2 * (ℓ : ℝ)) ≤
      chiSq221 z X ℓ (4 : ℤ) E := by
  have hnn := chiSqFourRepaired225_nonneg225 z X ℓ E
  rw [chiSqFourRepaired225_eq225 hℓ hz hzℓ] at hnn
  linarith

/-! ## The centred `μ_ℓ` form of the repaired statistic -/

/-- The class counts over `μ_ℓ` sum to the AP count when every value
is an `ℓ`-th root of unity (the extra `μ_{2ℓ}\μ_ℓ` classes are empty). -/
theorem sum_residueCount_muL225 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1)
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ℓ = 1) :
    (∑ v ∈ rootsOfUnityFinset221 ℓ, residueCount221 z X ℓ a E v) =
      ((apFinset169 X ℓ E).card : ℝ) := by
  have heq : (∑ v ∈ rootsOfUnityFinset221 ℓ,
        residueCount221 z X ℓ a E v) =
      ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        residueCount221 z X ℓ a E v :=
    Finset.sum_subset (rootsOfUnityFinset221_subset_two_mul225 hℓ)
      fun v hv hvm => residueCount221_eq_zero_of_not_mem225 hℓ hzℓ hv hvm
  rw [heq]
  exact sum_residueCount221 hℓ hz

/-- Centred-square expansion over a finset (generic algebra):
`∑(f v − c)² = ∑(f v)² − 2c∑f v + #{s}·c²`. -/
theorem sum_sq_sub_const225 {s : Finset ℂ} {f : ℂ → ℝ} (c : ℝ) :
    (∑ v ∈ s, (f v - c) ^ 2) =
      (∑ v ∈ s, (f v) ^ 2) - 2 * c * (∑ v ∈ s, f v) +
        (s.card : ℝ) * c ^ 2 := by
  have hexp : ∀ v : ℂ, (f v - c) ^ 2 =
      (f v) ^ 2 - (2 * c) * f v + c ^ 2 := fun v => by ring
  rw [Finset.sum_congr rfl (fun v _ => hexp v), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

/-- **Repaired statistic as the `μ_ℓ` centred sum (Phase 225):**
`chiSqFourRepaired225 = ∑_{v∈μ_ℓ}(N_v − N/ℓ)²` — equidistribution
inside `μ_ℓ`, with mean `N/ℓ` (not `N/(2ℓ)`).  Proof: split
`chiSq221` over `μ_{2ℓ} = μ_ℓ ⊔ (μ_{2ℓ}\μ_ℓ)`; the complement classes
are empty and contribute `ℓ·(N/(2ℓ))² = N²/(4ℓ)`, and recentring
from `N/(2ℓ)` to `N/ℓ` over `μ_ℓ` subtracts another `N²/(4ℓ)`; the
total `N²/(2ℓ)` is exactly the deleted principal term. -/
theorem chiSqFourRepaired225_eq_muL225 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} (hℓ : 0 < ℓ) {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1)
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) :
    chiSqFourRepaired225 z X ℓ E =
      ∑ v ∈ rootsOfUnityFinset221 ℓ,
        (residueCount221 z X ℓ (4 : ℤ) E v -
          ((apFinset169 X ℓ E).card : ℝ) / (ℓ : ℝ)) ^ 2 := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub := rootsOfUnityFinset221_subset_two_mul225 hℓ
  have hcardℓ : (rootsOfUnityFinset221 ℓ).card = ℓ :=
    card_rootsOfUnityFinset221 (by omega)
  have hcard2ℓ : (rootsOfUnityFinset221 (2 * ℓ)).card = 2 * ℓ :=
    card_rootsOfUnityFinset221 (by omega)
  have hcardiff : ((rootsOfUnityFinset221 (2 * ℓ) \
        rootsOfUnityFinset221 ℓ).card : ℝ) = (ℓ : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, hcard2ℓ, hcardℓ]
    have h2 : ((2 * ℓ - ℓ : ℕ) : ℝ) = (ℓ : ℝ) := by
      rw [show 2 * ℓ - ℓ = ℓ from by omega]
    exact h2
  have hsumN : (∑ v ∈ rootsOfUnityFinset221 ℓ,
        residueCount221 z X ℓ (4 : ℤ) E v) =
      ((apFinset169 X ℓ E).card : ℝ) :=
    sum_residueCount_muL225 hℓ hz hzℓ
  -- Split `chiSq221` at `μ_ℓ ⊆ μ_{2ℓ}`.
  have hcompl : (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ) \
        rootsOfUnityFinset221 ℓ,
        (residueCount221 z X ℓ (4 : ℤ) E v -
          ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) =
      (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (4 * (ℓ : ℝ)) := by
    have hterm : ∀ v ∈ rootsOfUnityFinset221 (2 * ℓ) \
          rootsOfUnityFinset221 ℓ,
        (residueCount221 z X ℓ (4 : ℤ) E v -
            ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 =
          ((((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) := by
      intro v hv
      have hv2 : v ∈ rootsOfUnityFinset221 (2 * ℓ) :=
        (Finset.mem_sdiff.mp hv).1
      have hvm : v ∉ rootsOfUnityFinset221 ℓ := by
        intro h
        exact (Finset.mem_sdiff.mp hv).2 h
      rw [residueCount221_eq_zero_of_not_mem225 hℓ hzℓ hv2 hvm]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcardiff]
    field_simp
    ring
  have hsplit : chiSq221 z X ℓ (4 : ℤ) E =
      (∑ v ∈ rootsOfUnityFinset221 ℓ,
        (residueCount221 z X ℓ (4 : ℤ) E v -
          ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) +
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (4 * (ℓ : ℝ)) := by
    have hsdiff := Finset.sum_sdiff hsub
      (f := fun v => (residueCount221 z X ℓ (4 : ℤ) E v -
        ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2)
    unfold chiSq221
    linarith [hsdiff, hcompl]
  -- Recentring `N/(2ℓ) → N/ℓ` over `μ_ℓ` subtracts `N²/(4ℓ)`.
  have hrecentre : (∑ v ∈ rootsOfUnityFinset221 ℓ,
        (residueCount221 z X ℓ (4 : ℤ) E v -
          ((apFinset169 X ℓ E).card : ℝ) / (ℓ : ℝ)) ^ 2) =
      (∑ v ∈ rootsOfUnityFinset221 ℓ,
        (residueCount221 z X ℓ (4 : ℤ) E v -
          ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) -
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (4 * (ℓ : ℝ)) := by
    rw [sum_sq_sub_const225, sum_sq_sub_const225, hsumN, hcardℓ]
    field_simp
    ring
  have hhalf : (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (2 * (ℓ : ℝ)) =
      (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (4 * (ℓ : ℝ)) +
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (4 * (ℓ : ℝ)) := by
    field_simp
    ring
  rw [chiSqFourRepaired225_eq225 hℓ hz hzℓ, hsplit]
  linarith [hrecentre, hhalf]

/-- **Repaired Parseval identity, `μ_ℓ` form (Phase 225):**
`∑_{j≠0,ℓ}‖S_j^{(4)}‖² = (2ℓ)·∑_{v∈μ_ℓ}(N_v − N/ℓ)²`, mirroring
`parseval_signed221` with the `μ_{2ℓ}` centred sum replaced by the
`μ_ℓ` centred sum. -/
theorem sum_norm_four_repaired_eq_muL225 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} (hℓ : 0 < ℓ) {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1)
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) :
    (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        ‖kummerCharSumZ220 z X ℓ (4 : ℤ) E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * ∑ v ∈ rootsOfUnityFinset221 ℓ,
        (residueCount221 z X ℓ (4 : ℤ) E v -
          ((apFinset169 X ℓ E).card : ℝ) / (ℓ : ℝ)) ^ 2 := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        ‖kummerCharSumZ220 z X ℓ (4 : ℤ) E j‖ ^ 2)
      = (2 * (ℓ : ℝ)) * chiSqFourRepaired225 z X ℓ E := by
        unfold chiSqFourRepaired225
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * (ℓ : ℝ)) ≠ 0),
          one_mul]
    _ = (2 * (ℓ : ℝ)) * ∑ v ∈ rootsOfUnityFinset221 ℓ,
          (residueCount221 z X ℓ (4 : ℤ) E v -
            ((apFinset169 X ℓ E).card : ℝ) / (ℓ : ℝ)) ^ 2 := by
        rw [chiSqFourRepaired225_eq_muL225 hℓ hz hzℓ]

/-- **Combined repaired object decomposed (Phase 225):**
`chiSqRepaired225 X ℓ k = chiSqFourRepaired225^{(powResidue)} +
chiSq221^{(k)}` at prime `ℓ`, `k ≠ 0` (the `a = k` piece is Phase
221's Parseval normalisation of the unchanged `j ≠ 0` sum). -/
theorem chiSqRepaired225_eq_add225 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) :
    chiSqRepaired225 X ℓ k =
      chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k) +
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) := by
  have hℓR : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hℓp.pos.ne')
  have hparsek := parseval_signed221169 (X := X) hℓp.pos
    (a := k) (E := Ek' ℓ k)
    (fun p hp => powResidueVal169_pow_mk221 hℓp hk hp)
  unfold chiSqRepaired225 chiSqFourRepaired225 chiSq221
  congr 1
  rw [hparsek, ← mul_assoc, inv_mul_cancel₀ hℓR, one_mul]

/-! ## Cauchy–Schwarz against the repaired sum -/

/-- **Cauchy–Schwarz in `j` against any repaired sum (Phase 225):**
for `rest ⊆ {j ≠ 0}`,
`‖(2ℓ)⁻¹∑_{j∈rest}S_j‖ ≤ √((2ℓ)⁻¹∑_{j∈rest}‖S_j‖²)`.
Same proof as `signed_norm_le_sqrt_chiSq221`, with the repaired sum
in place of `chiSq221` (the identity `(2ℓ)·rep = ∑_{rest}‖S_j‖²` is
 definitional here). -/
theorem signed_norm_le_sqrt_repaired225 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ} {E : Finset ℕ}
    {rest : Finset ℕ} (hrest : rest ⊆ (Finset.range (2 * ℓ)).erase 0) :
    ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ rest, kummerCharSumZ220 z X ℓ a E j‖ ≤
      Real.sqrt ((2 * (ℓ : ℝ))⁻¹ *
        ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have h2ℓR : (0 : ℝ) < 2 * (ℓ : ℝ) := by linarith
  have hcard : (rest.card : ℝ) ≤ 2 * (ℓ : ℝ) := by
    have h1 : rest.card ≤ 2 * ℓ := by
      calc rest.card ≤ ((Finset.range (2 * ℓ)).erase 0).card :=
            Finset.card_le_card hrest
        _ ≤ (Finset.range (2 * ℓ)).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ = 2 * ℓ := Finset.card_range _
    have h2 : ((rest.card : ℕ) : ℝ) ≤ (((2 * ℓ : ℕ)) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2
  have hrep_eq : (2 * (ℓ : ℝ)) * ((2 * (ℓ : ℝ))⁻¹ *
        ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ h2ℓR.ne', one_mul]
  have hsum_nn : (0 : ℝ) ≤
      ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsqrtle : Real.sqrt ((rest.card : ℝ) *
        ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) ≤
      (2 * (ℓ : ℝ)) * Real.sqrt ((2 * (ℓ : ℝ))⁻¹ *
        ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) := by
    have hprod : (rest.card : ℝ) *
          ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 ≤
        (2 * (ℓ : ℝ)) * ((2 * (ℓ : ℝ)) * ((2 * (ℓ : ℝ))⁻¹ *
          ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2)) := by
      rw [hrep_eq]
      exact mul_le_mul_of_nonneg_right hcard hsum_nn
    calc Real.sqrt ((rest.card : ℝ) *
          ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2)
        ≤ Real.sqrt ((2 * (ℓ : ℝ)) *
            ((2 * (ℓ : ℝ)) * ((2 * (ℓ : ℝ))⁻¹ *
              ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2))) :=
          Real.sqrt_le_sqrt hprod
      _ = (2 * (ℓ : ℝ)) * Real.sqrt ((2 * (ℓ : ℝ))⁻¹ *
            ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) := by
          have heq : (2 * (ℓ : ℝ)) * ((2 * (ℓ : ℝ)) * ((2 * (ℓ : ℝ))⁻¹ *
                ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2)) =
              ((2 * (ℓ : ℝ)) ^ 2) * ((2 * (ℓ : ℝ))⁻¹ *
                ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) := by ring
          rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2ℓR.le]
  have hnormfactor : ‖(2 * ℓ : ℂ)⁻¹ *
        ∑ j ∈ rest, kummerCharSumZ220 z X ℓ a E j‖ =
      (2 * (ℓ : ℝ))⁻¹ *
        ‖∑ j ∈ rest, kummerCharSumZ220 z X ℓ a E j‖ := by
    rw [norm_mul, norm_inv]
    have hnorm2ℓ : ‖(2 * ℓ : ℂ)‖ = 2 * (ℓ : ℝ) := by
      rw [show (2 * ℓ : ℂ) = ((2 * ℓ : ℕ) : ℂ) by push_cast; ring]
      simp
    rw [hnorm2ℓ]
  calc ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ rest, kummerCharSumZ220 z X ℓ a E j‖
      = (2 * (ℓ : ℝ))⁻¹ *
          ‖∑ j ∈ rest, kummerCharSumZ220 z X ℓ a E j‖ := hnormfactor
    _ ≤ (2 * (ℓ : ℝ))⁻¹ *
          ((2 * (ℓ : ℝ)) * Real.sqrt ((2 * (ℓ : ℝ))⁻¹ *
            ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le_sqrt_card_mul221).trans hsqrtle)
          (inv_nonneg.mpr h2ℓR.le)
    _ = Real.sqrt ((2 * (ℓ : ℝ))⁻¹ *
          ∑ j ∈ rest, ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2ℓR.ne', one_mul]

/-- **Per-level repaired bound (Phase 225):**
`kummerSignedDev220 ≤ √(chiSqFourRepaired225) + √(chiSq221^{(k)})`.
The `a = 4` term uses `signed_norm_le_sqrt_repaired225` on the
signed index set `j ≠ 0, ℓ`; the `a = k` term is Phase 221's. -/
theorem kummerSignedDev220_le_sqrt_repaired225 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDev220 X ℓ k ≤
      Real.sqrt (chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) +
        Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) := by
  rw [← kummerSignedDevZ220_eq_canonical220 admissible220_powResidueVal169
    hℓp h3 hk X]
  unfold kummerSignedDevZ220
  exact add_le_add
    (signed_norm_le_sqrt_repaired225 hℓp.pos (Finset.erase_subset _ _))
    (signed_norm_le_sqrt_chiSq221 hℓp.pos
      (fun p hp => powResidueVal169_pow_mk221 hℓp hk hp)
      (Finset.Subset.refl _))

/-- **Signed cross-check (Phase 225):** the norm of the Phase 220
signed sum over the repaired index set `j ≠ 0, ℓ` for `a = 4` is
`|N₁ − N/ℓ|` (Phase 220 Canonical, via
`signedSumFour_collapsed221SC`'s index set).  Together with the
previous theorem: `|N₁ − N/ℓ| ≤ √(chiSqFourRepaired225)`. -/
theorem signedFour_norm_eq_abs225 {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    ‖(2 * ℓ : ℂ)⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ =
      |(((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| := by
  have h := signedSumFour_eq220 admissible220_powResidueVal169
    hℓp hℓ3 hk X
  simp only [kummerCharSumZ220_powResidueVal169] at h
  rw [h, Complex.norm_real, Real.norm_eq_abs]

/-! ## Repaired diagonal and summed decomposition -/

/-- The repaired `a = 4` diagonal is nonnegative for `ℓ ≥ 1`. -/
theorem diagChiSqFourRepaired225_nonneg225 {X ℓ : ℕ} (hℓ : 0 < ℓ)
    (E : Finset ℕ) : 0 ≤ diagChiSqFourRepaired225 X ℓ E := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  unfold diagChiSqFourRepaired225
  apply mul_nonneg _ (Nat.cast_nonneg _)
  apply div_nonneg _ (by positivity)
  linarith

/-- The repaired `a = 4` diagonal is `≤` Phase 222's diagonal
(`(2ℓ−2)/(2ℓ) ≤ (2ℓ−1)/(2ℓ)`), for `ℓ ≥ 1`. -/
theorem diagChiSqFourRepaired225_le_diag222 {X ℓ : ℕ} (hℓ : 0 < ℓ)
    (E : Finset ℕ) :
    diagChiSqFourRepaired225 X ℓ E ≤ diagChiSq222 X ℓ E := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hfrac : (2 * (ℓ : ℝ) - 2) / (2 * (ℓ : ℝ)) ≤
      (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold diagChiSqFourRepaired225 diagChiSq222
  exact mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)

/-- **Summed repaired diagonals eventually at scale (Phase 225):**
both repaired diagonal sums (the new `a = 4` diagonal, `≤` the
original by the previous lemma, and the unchanged `a = k` diagonal)
are `≤ X√X/(log X)^6` eventually — Phase 222's
`diagSum_eventually_le222`. -/
theorem diagSumRepaired_eventually_le225 (k : ℤ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRange169 X, diagChiSqFourRepaired225 X ℓ (E4' ℓ k)) ≤
        (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ∧
      (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)) ≤
        (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
  obtain ⟨X₀, hX₀⟩ := diagSum_eventually_le222 k
  refine ⟨X₀, fun X hX => ⟨?_, (hX₀ X hX).2⟩⟩
  refine le_trans ?_ (hX₀ X hX).1
  apply Finset.sum_le_sum
  intro ℓ hℓ
  have hℓ0 : 0 < ℓ := by
    have := (mem_levelRange169.mp hℓ).1
    omega
  exact diagChiSqFourRepaired225_le_diag222 hℓ0 (E4' ℓ k)

/-- Per-level repaired decomposition for `a = 4` (Phase 225). -/
theorem chiSqFourRepaired225_eq_diag_add_off225 (z : ℕ → ℕ → ℤ → ℂ)
    (X ℓ : ℕ) (E : Finset ℕ) :
    chiSqFourRepaired225 z X ℓ E =
      diagChiSqFourRepaired225 X ℓ E +
        offDiagChiSqFourRepaired225 z X ℓ E := by
  rw [offDiagChiSqFourRepaired225]
  ring

/-- **Summed repaired decomposition (Phase 225):**
`∑_ℓ chiSqFourRepaired = ∑_ℓ diagRep + ∑_ℓ offRep`. -/
theorem sum_chiSqFourRepaired225_eq_diag_add_off225 (z : ℕ → ℕ → ℤ → ℂ)
    (X : ℕ) (E : ℕ → Finset ℕ) :
    (∑ ℓ ∈ levelRange169 X, chiSqFourRepaired225 z X ℓ (E ℓ)) =
      (∑ ℓ ∈ levelRange169 X, diagChiSqFourRepaired225 X ℓ (E ℓ)) +
        ∑ ℓ ∈ levelRange169 X, offDiagChiSqFourRepaired225 z X ℓ (E ℓ) := by
  calc (∑ ℓ ∈ levelRange169 X, chiSqFourRepaired225 z X ℓ (E ℓ))
      = ∑ ℓ ∈ levelRange169 X,
          (diagChiSqFourRepaired225 X ℓ (E ℓ) +
            offDiagChiSqFourRepaired225 z X ℓ (E ℓ)) :=
        Finset.sum_congr rfl fun ℓ _ =>
          chiSqFourRepaired225_eq_diag_add_off225 z X ℓ (E ℓ)
    _ = (∑ ℓ ∈ levelRange169 X, diagChiSqFourRepaired225 X ℓ (E ℓ)) +
          ∑ ℓ ∈ levelRange169 X,
            offDiagChiSqFourRepaired225 z X ℓ (E ℓ) :=
        Finset.sum_add_distrib

/-! ## The repaired hypotheses and the tight implication -/

/-- **Summed repaired `χ²` hypothesis (Phase 225; open, named):** the
repaired `a = 4` statistic `chiSqFourRepaired225` (= the `μ_ℓ`
centred sum) and the unchanged `a = k` statistic `chiSq221`, summed
over `levelRange169 X`, are each `≤ C·X√X/(log X)^6`.  Identical in
scale and shape to `DyadicChiSqHyp221`, with the structurally forced
`N²/(2ℓ)` principal term removed from the `a = 4` summand. -/
def DyadicChiSqRepairedHyp225 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
        chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ∧
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Repaired summed `χ²` ⟹ signed remainder (Phase 225; Tier A):**
`DyadicChiSqRepairedHyp225 k → KummerSignedRemainder220 k`
(`k ≠ 0`), constant `2√(2C)`, by
`kummerSignedDev220_le_sqrt_repaired225`, Cauchy–Schwarz in `ℓ`
(`sum_sqrt_le_sqrt_card_mul221`) and `dyadic_arith221` — exactly the
Phase 221 assembly with `chiSqFourRepaired225` in place of
`chiSq221^{(4)}`. -/
theorem KummerSignedRemainder220_of_dyadicRepaired225 {k : ℤ}
    (hk : k ≠ 0) (h : DyadicChiSqRepairedHyp225 k) :
    KummerSignedRemainder220 k := by
  obtain ⟨C, hC, X₀, hCbound⟩ := h
  have hCpos : (0 : ℝ) < 2 * Real.sqrt (2 * C) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨2 * Real.sqrt (2 * C), hCpos, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  obtain ⟨hsum4, hsumk⟩ := hCbound X hX₀
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
    card_levelRange169_le X hX16
  calc (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X,
          (Real.sqrt (chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) +
            Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact kummerSignedDev220_le_sqrt_repaired225 hℓp h3 hk X
    _ = (∑ ℓ ∈ levelRange169 X,
          Real.sqrt (chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k))) +
        (∑ ℓ ∈ levelRange169 X,
          Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))) :=
        Finset.sum_add_distrib
    _ ≤ Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X,
            chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) +
        Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) :=
        add_le_add
          (sum_sqrt_le_sqrt_card_mul221 fun ℓ _ =>
            chiSqFourRepaired225_nonneg225 _ _ _ _)
          (sum_sqrt_le_sqrt_card_mul221 fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
    _ ≤ (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        dyadic_arith221 (Nat.cast_nonneg _) hC.le hlog1 hcard
          (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun ℓ _ => chiSqFourRepaired225_nonneg225 _ _ _ _)
          (Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
          hsum4 hsumk

/-- **Off-diagonal repaired `χ²` hypothesis (Phase 225; open,
named):** the summed repaired off-diagonal parts
`∑_ℓ offDiagChiSqFourRepaired225_ℓ` (for `a = 4` on `E4' ℓ k`) and
`∑_ℓ offDiagChiSqRepairedK225_ℓ` (for `a = k` on `Ek' ℓ k`, equal to
Phase 222's off-diagonal) are `O(X√X/(log X)^6)` in absolute value —
the same scale as `OffDiagChiSqHyp222`, for the repaired statistics.
By the repaired Parseval identities the content beyond the proved
diagonal is exactly the `p ≠ p'` pair sums over `j ≠ 0, ℓ` (for
`a = 4`) resp. `j ≠ 0` (for `a = k`). -/
def OffDiagChiSqRepairedHyp225 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |∑ ℓ ∈ levelRange169 X,
        offDiagChiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)| ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ∧
    |∑ ℓ ∈ levelRange169 X,
        offDiagChiSqRepairedK225 powResidueVal169 X ℓ k (Ek' ℓ k)| ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Repaired off-diagonal ⟹ repaired summed `χ²` (Phase 225;
Tier A):** `OffDiagChiSqRepairedHyp225 k →
DyadicChiSqRepairedHyp225 k`, constant `C + 1` (the proved repaired
diagonal, `diagSumRepaired_eventually_le225`).  Mirror of Phase
222's `DyadicChiSqHyp221_of_offDiag222`. -/
theorem DyadicChiSqRepairedHyp225_of_offDiag225 {k : ℤ}
    (h : OffDiagChiSqRepairedHyp225 k) :
    DyadicChiSqRepairedHyp225 k := by
  obtain ⟨C, hC, X₀off, hoff⟩ := h
  obtain ⟨X₀diag, hdiag⟩ := diagSumRepaired_eventually_le225 k
  refine ⟨C + 1, by linarith, max X₀off X₀diag, fun X hX => ?_⟩
  have hoffX := hoff X ((le_max_left X₀off X₀diag).trans hX)
  have hdiagX := hdiag X ((le_max_right X₀off X₀diag).trans hX)
  have h4 : (∑ ℓ ∈ levelRange169 X,
        chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) ≤
      (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have hsum := sum_chiSqFourRepaired225_eq_diag_add_off225
      powResidueVal169 X (fun ℓ => E4' ℓ k)
    have hoff4 : (∑ ℓ ∈ levelRange169 X,
          offDiagChiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) ≤
        |∑ ℓ ∈ levelRange169 X,
          offDiagChiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)| :=
      le_abs_self _
    calc (∑ ℓ ∈ levelRange169 X,
          chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k))
        = (∑ ℓ ∈ levelRange169 X, diagChiSqFourRepaired225 X ℓ (E4' ℓ k)) +
            ∑ ℓ ∈ levelRange169 X,
              offDiagChiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k) :=
          hsum
      _ ≤ ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
            C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          linarith [hdiagX.1, hoff4, hoffX.1]
      _ = (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          ring
  have hk2 : (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have hsum := sum_chiSq221_eq_diag_add_off222 powResidueVal169 X k
      (fun ℓ => Ek' ℓ k)
    have hoffk_eq : (∑ ℓ ∈ levelRange169 X,
          offDiagChiSqRepairedK225 powResidueVal169 X ℓ k (Ek' ℓ k)) =
        ∑ ℓ ∈ levelRange169 X,
          offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k) :=
      Finset.sum_congr rfl fun ℓ _ => offDiagChiSqRepairedK225_eq222 _ _ _ _ _
    have hoffk : (∑ ℓ ∈ levelRange169 X,
          offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
        |∑ ℓ ∈ levelRange169 X,
          offDiagChiSqRepairedK225 powResidueVal169 X ℓ k (Ek' ℓ k)| := by
      rw [← hoffk_eq]
      exact le_abs_self _
    calc (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
        = (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)) +
            ∑ ℓ ∈ levelRange169 X,
              offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k) := hsum
      _ ≤ ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
            C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          linarith [hdiagX.2, hoffk, hoffX.2]
      _ = (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          ring
  exact ⟨h4, hk2⟩

/-- **Tight repair implication (Phase 225; Tier A headline):**
`OffDiagChiSqRepairedHyp225 k → KummerSignedRemainder220 k`
(`k ≠ 0`), by the proved diagonal
(`DyadicChiSqRepairedHyp225_of_offDiag225`) and Cauchy–Schwarz in
`j` and `ℓ` against the repaired sums
(`KummerSignedRemainder220_of_dyadicRepaired225`).  The repaired
hypothesis therefore discharges exactly the signed Kummer remainder
Phase 220 consumes — with the structurally false `j = ℓ` principal
term deleted from the `a = 4` statistic. -/
theorem kummerSignedRemainder_of_repaired225 {k : ℤ} (hk : k ≠ 0)
    (h : OffDiagChiSqRepairedHyp225 k) : KummerSignedRemainder220 k :=
  KummerSignedRemainder220_of_dyadicRepaired225 hk
    (DyadicChiSqRepairedHyp225_of_offDiag225 h)

/-- **Converse (Phase 225):** `DyadicChiSqRepairedHyp225 k →
OffDiagChiSqRepairedHyp225 k`, constant `C + 1`: per family
`|∑offRep| = |∑rep − ∑diagRep| ≤ ∑rep + ∑diagRep` (both sums
nonnegative), bounded by `C·scale + scale`.  Hence, modulo the
proved repaired diagonal, the off-diagonal and summed repaired
hypotheses are equivalent — the repair is tight in both directions.
Mirror of Phase 222's `OffDiagChiSqHyp222_of_dyadic222`. -/
theorem OffDiagChiSqRepairedHyp225_of_dyadic225 {k : ℤ}
    (h : DyadicChiSqRepairedHyp225 k) :
    OffDiagChiSqRepairedHyp225 k := by
  obtain ⟨C, hC, X₀dyad, hdyad⟩ := h
  obtain ⟨X₀diag, hdiag⟩ := diagSumRepaired_eventually_le225 k
  refine ⟨C + 1, by linarith, max X₀dyad X₀diag, fun X hX => ?_⟩
  have hdyadX := hdyad X ((le_max_left X₀dyad X₀diag).trans hX)
  have hdiagX := hdiag X ((le_max_right X₀dyad X₀diag).trans hX)
  have hgen4 : |∑ ℓ ∈ levelRange169 X,
        offDiagChiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)| ≤
      (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have hsum := sum_chiSqFourRepaired225_eq_diag_add_off225
      powResidueVal169 X (fun ℓ => E4' ℓ k)
    have hrepnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
        chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k) :=
      Finset.sum_nonneg fun ℓ _ => chiSqFourRepaired225_nonneg225 _ _ _ _
    have hdiagnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
        diagChiSqFourRepaired225 X ℓ (E4' ℓ k) :=
      Finset.sum_nonneg fun ℓ hℓ =>
        diagChiSqFourRepaired225_nonneg225 (by
          have := (mem_levelRange169.mp hℓ).1
          omega) _
    have hoff_eq : (∑ ℓ ∈ levelRange169 X,
          offDiagChiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) =
        (∑ ℓ ∈ levelRange169 X,
          chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) -
          ∑ ℓ ∈ levelRange169 X,
            diagChiSqFourRepaired225 X ℓ (E4' ℓ k) := by linarith [hsum]
    calc |∑ ℓ ∈ levelRange169 X,
          offDiagChiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)|
        = |(∑ ℓ ∈ levelRange169 X,
            chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) -
            ∑ ℓ ∈ levelRange169 X,
              diagChiSqFourRepaired225 X ℓ (E4' ℓ k)| := by rw [hoff_eq]
      _ ≤ |∑ ℓ ∈ levelRange169 X,
            chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)| +
            |∑ ℓ ∈ levelRange169 X,
              diagChiSqFourRepaired225 X ℓ (E4' ℓ k)| := abs_sub _ _
      _ = (∑ ℓ ∈ levelRange169 X,
            chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k)) +
            ∑ ℓ ∈ levelRange169 X,
              diagChiSqFourRepaired225 X ℓ (E4' ℓ k) := by
          rw [abs_of_nonneg hrepnn, abs_of_nonneg hdiagnn]
      _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 +
            (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 :=
          add_le_add hdyadX.1 hdiagX.1
      _ = (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          ring
  have hgenk : |∑ ℓ ∈ levelRange169 X,
        offDiagChiSqRepairedK225 powResidueVal169 X ℓ k (Ek' ℓ k)| ≤
      (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have hsum := sum_chiSq221_eq_diag_add_off222 powResidueVal169 X k
      (fun ℓ => Ek' ℓ k)
    have hrepnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) :=
      Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _
    have hdiagnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
        diagChiSq222 X ℓ (Ek' ℓ k) :=
      Finset.sum_nonneg fun ℓ hℓ =>
        diagChiSq222_nonneg (by
          have := (mem_levelRange169.mp hℓ).1
          omega) _
    have hoff_eq : (∑ ℓ ∈ levelRange169 X,
          offDiagChiSqRepairedK225 powResidueVal169 X ℓ k (Ek' ℓ k)) =
        (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) -
          ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) := by
      have hcongr : (∑ ℓ ∈ levelRange169 X,
            offDiagChiSqRepairedK225 powResidueVal169 X ℓ k (Ek' ℓ k)) =
          ∑ ℓ ∈ levelRange169 X,
            offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k) :=
        Finset.sum_congr rfl fun ℓ _ => offDiagChiSqRepairedK225_eq222 _ _ _ _ _
      rw [hcongr]
      linarith [hsum]
    calc |∑ ℓ ∈ levelRange169 X,
          offDiagChiSqRepairedK225 powResidueVal169 X ℓ k (Ek' ℓ k)|
        = |(∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) -
            ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)| := by
          rw [hoff_eq]
      _ ≤ |∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)| +
            |∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)| :=
          abs_sub _ _
      _ = (∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) +
            ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) := by
          rw [abs_of_nonneg hrepnn, abs_of_nonneg hdiagnn]
      _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 +
            (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 :=
          add_le_add hdyadX.2 hdiagX.2
      _ = (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          ring
  exact ⟨hgen4, hgenk⟩

end ProofGen.Erdos479
