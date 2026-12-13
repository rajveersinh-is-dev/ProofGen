module

public import ProofGen.Erdos479.Phase224Shortcut2
public import ProofGen.Erdos479.Phase220Cubic

/-!
# Erdős Problem 479: Phase 225 — the equal-value pair sum (Kummer round 7)

## Setting and audit (read first)

Phase 222 (`Phase222Shortcut.lean:547` `EqualValuePairHyp222`) bounds
`∑_{med} 2ℓ·offDiagSum222` at the scale `C·X²/(log X)^{A+1}`; Phase 223
(`Phase223Orthogonality.lean:151` `eqIndicator223`,
`:355` `twoMul_offDiagPairs223`) recorded the exact identity
`2ℓ·OffEq = ∑_{j≠0}‖S_j‖² + N² − 2ℓN`, i.e. the equal-pair count carries a
principal term that no `j ≠ 0` bound controls; Phase 224
(`Phase224Shortcut2.lean`, `PrincipalPairHyp223 0 k` proved) removed the
principal-pair input at `A = 0` only.  The computational truth gate
(`research/phase224/computational/TRUTH_GATE.md` §3, evidence only) shows the
truncated equal-value ratio grows like `(log X)^{A-1}`: at a fixed level the
equal count is `Θ(N²)`, hence `Θ(X²/(log X)²)`, above the `A ≥ 2` target scale.

This file therefore proves the *centered* exact reduction at `ℓ = 3`, `a = 4`,
and states precisely why centering is essential.  For `z_p ∈ {1, ω, ω²}`
(`ω = omega220`, Phase220Cubic) with fiber counts `N₁, N_ω, N_{ω²}`, `N` the AP
count, `M = N − N₁ = N_ω + N_{ω²}` and `D = N_ω − N_{ω²}`:

`EP₃ = N₁² + N_ω² + N_{ω²}² = (N₁² + M²/2) + D²/2`   (`equalPairs_three_eq_principal_add225`)

The bracket is the principal term.  By Phase 220 Cubic
(`tendsto_cubicResidueAP220`, split density `1/6`; `tendsto_apFinset169_three170`,
AP density `1/2`): `N₁·logX/X → 1/6` and `M·logX/X → 1/3` here
(`tendsto_cubeCount_one225`, `tendsto_cubeNonprincipal225`), so the principal
term is `~ X²/(12·(log X)²)` (`tendsto_cubePrincipal_scaled225`) and eventually
`≥ X²/(24·(log X)²)` (`cubePrincipal_lower_eventually225`).  Hence the
*uncentered* `ℓ = 3` term `6·OffEq` exceeds the `A ≥ 2` scale by the factor
`(log X)^{A-1}` (the truth-gate growth): no bound on `D` alone can make the
uncentered statement true at `A ≥ 2`, and the literal `EqualValuePairHyp222`
sums over `mediumRange221 X` (in which `3` occurs only in the window
`(log X)^{1/4} ≤ 3 ≤ (log X)^{1/2}`), not the singleton `{3}`.  The theorem
`equalPair_three_reduced225` is accordingly stated for the single-level
centered analogue `EqualPairThreeCentered225` at exactly the
`EqualValuePairHyp222` scale, and is an `iff` with the named cubic-difference
(Hecke) bound `CubicCharSumSmall225`, via the exact identity
`6·OffEq₃ − 6·(principal − N) = 3D²`.  Moreover `D` is the Hecke imaginary
part: `Im S₁ = (√3/2)·D` (`im_kummerCharSum169_three225`), `S₁` the `j = 1`
Kummer sum at `ℓ = 3`, `a = 4`; `CubicCharSumSmall225` is equivalent to the
same scale bound on `(Im S₁)²` (`cubicCharSumSmall225_iff_im225`).

What is *not* proved: `CubicCharSumSmall225` itself (it separates `ω` from
`ω²`, relative equidistribution over `ℚ(ω)` — absent from the tree, cf.
Phase220Cubic header: the split count sees only `Re S₁`, which *is* proved
`o(X/log X)` there, while `Im S₁`/the norm is choice-sensitive), the literal
`EqualValuePairHyp222 A k` for any `A`, and Erdős 479.  No infinitude claimed.

## Tier summary

* Tier A (exact identities/bounds, unconditional): pair-sum orthogonality and
  the trivial bounds `N ≤ EP ≤ N²` (§1); cube classification, fiber formula
  `EP₃ = ∑_v N_v²`, `EP₃ = principal + D²/2`, centered `iff`
  `equalPair_three_reduced225`, `Im S₁ = (√3/2)D` and its `iff` (§§2–3).
* Tier B (density from tree PIT): `N₁·logX/X → 1/6`, `M·logX/X → 1/3`,
  principal `~ X²/(12(logX)²)` and the eventual lower bound (§4) — these are
  Phase 220 Cubic's qualitative fixed-field PIT consequences, no rate.
* Named/open: `CubicCharSumSmall225 A k` (equidistribution of `ω` vs `ω²`).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology ComplexConjugate

/-! ## 1. Pair-sum orthogonality and trivial bounds (general level) -/

/-- **Equal pairs as an indicator double sum (Phase 225):**
`#{p,p' : z_p = z_{p'}} = ∑_{p,p'} [z_p = z_{p'}]` in `ℝ`.  This is the
summed form of Phase 223's `eqIndicator223`. -/
theorem equalPairs221_eq_sum_indicator225 {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} :
    (equalPairs221 X ℓ a E : ℝ) =
      ∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
        (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
          then (1 : ℝ) else 0) := by
  unfold equalPairs221
  rw [← Finset.sum_product', ← Finset.sum_filter]
  simp

/-- **Summed orthogonality (Phase 225):** summing Phase 223's
`eqIndicator223` over all pairs,
`EP = (2ℓ)⁻¹ ∑_{p,p'} ∑_{j<2ℓ} z_p^j conj(z_{p'}^j)` in `ℂ`, for values with
`z^{2ℓ} = 1` on the AP finset. -/
theorem equalPairs221_eq_sum_indicator_complex225 {X ℓ : ℕ} {a : ℤ}
    {E : Finset ℕ} (hℓ : ℓ ≠ 0)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (powResidueVal169 p ℓ a) ^ (2 * ℓ) = 1) :
    (equalPairs221 X ℓ a E : ℂ) =
      ((2 * ℓ : ℕ) : ℂ)⁻¹ * ∑ p ∈ apFinset169 X ℓ E,
        ∑ p' ∈ apFinset169 X ℓ E, ∑ j ∈ Finset.range (2 * ℓ),
          (powResidueVal169 p ℓ a) ^ j *
            (starRingEnd ℂ) ((powResidueVal169 p' ℓ a) ^ j) := by
  have hR : (equalPairs221 X ℓ a E : ℝ) =
      ∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
        (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
          then (1 : ℝ) else 0) :=
    equalPairs221_eq_sum_indicator225
  have hC : (equalPairs221 X ℓ a E : ℂ) =
      ∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
        (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
          then (1 : ℂ) else 0) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hR
    push_cast at h
    rw [h]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro p' _
    by_cases hpp : powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a <;> simp [hpp]
  rw [hC]
  have hterm : ∀ p ∈ apFinset169 X ℓ E, ∀ p' ∈ apFinset169 X ℓ E,
      (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
          then (1 : ℂ) else 0) =
        ((2 * ℓ : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * ℓ),
          (powResidueVal169 p ℓ a) ^ j *
            (starRingEnd ℂ) ((powResidueVal169 p' ℓ a) ^ j) := by
    intro p hp p' hp'
    have hm : (2 * ℓ) ≠ 0 := by omega
    have h := eqIndicator223 hm (hz p hp) (hz p' hp')
    convert h using 2
  rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (hterm p hp))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]

/-- **Trivial upper bound (Phase 225):** `EP ≤ N²`, since equal pairs are a
subset of all ordered pairs. -/
theorem equalPairs221_le_card_sq225 {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} :
    equalPairs221 X ℓ a E ≤ (apFinset169 X ℓ E).card ^ 2 := by
  unfold equalPairs221
  calc ((apFinset169 X ℓ E ×ˢ apFinset169 X ℓ E).filter
          (fun pq => powResidueVal169 pq.1 ℓ a =
            powResidueVal169 pq.2 ℓ a)).card
      ≤ (apFinset169 X ℓ E ×ˢ apFinset169 X ℓ E).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = (apFinset169 X ℓ E).card ^ 2 := by
        rw [Finset.card_product, pow_two]

/-- **Trivial lower bound (Phase 225):** `N ≤ EP`, the diagonal
`p ↦ (p,p)` being an injection into the equal pairs. -/
theorem card_le_equalPairs221225 {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} :
    (apFinset169 X ℓ E).card ≤ equalPairs221 X ℓ a E := by
  unfold equalPairs221
  have hsub : (apFinset169 X ℓ E).image (fun p => (p, p)) ⊆
      (apFinset169 X ℓ E ×ˢ apFinset169 X ℓ E).filter
        (fun pq => powResidueVal169 pq.1 ℓ a =
          powResidueVal169 pq.2 ℓ a) := by
    intro pq hpq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpq
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩
  have hinj : Function.Injective (fun p : ℕ => (p, p)) := by
    intro x y h
    exact congrArg Prod.fst h
  calc (apFinset169 X ℓ E).card
      = ((apFinset169 X ℓ E).image (fun p => (p, p))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((apFinset169 X ℓ E ×ˢ apFinset169 X ℓ E).filter
          (fun pq => powResidueVal169 pq.1 ℓ a =
            powResidueVal169 pq.2 ℓ a)).card :=
        Finset.card_le_card hsub

/-! ## 2. The cube classes at `ℓ = 3`, `a = 4` -/

/-- On the `ℓ = 3`, `a = 4` AP finset every value is a cube root of unity
(spec clause 3 of `powResidueVal169_spec`). -/
theorem powResidueVal169_four_three_pow_three225 {X : ℕ} {k : ℤ} {p : ℕ}
    (hp : p ∈ apFinset169 X 3 (E4' 3 k)) :
    (powResidueVal169 p 3 (4 : ℤ)) ^ 3 = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha : ((4 : ℤ) : ZMod p) ≠ 0 :=
    four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE
  exact (powResidueVal169_spec p 3 (4 : ℤ) (by norm_num) hpprime hdvd ha).2.2 rfl

/-- `ω² ≠ 1` for `ω = omega220` (Phase220Cubic), via `IsPrimitiveRoot.pow_inj`. -/
theorem omega220_sq_ne_one225 : omega220 ^ 2 ≠ 1 := by
  intro h
  have h01 : omega220 ^ 2 = omega220 ^ 0 := by rw [h, pow_zero]
  have := omega220_prim220.pow_inj (i := 2) (j := 0) (by norm_num) (by norm_num) h01
  norm_num at this

/-- `ω² ≠ ω` for `ω = omega220`, via `IsPrimitiveRoot.pow_inj`. -/
theorem omega220_sq_ne_omega220225 : omega220 ^ 2 ≠ omega220 := by
  intro h
  have h21 : omega220 ^ 2 = omega220 ^ 1 := by rw [h, pow_one]
  have := omega220_prim220.pow_inj (i := 2) (j := 1) (by norm_num) (by norm_num) h21
  norm_num at this

/-- `(ω²).im = −√3/2` for `ω = omega220`. -/
theorem omega220_sq_im225 : (omega220 ^ 2).im = -(Real.sqrt 3 / 2) := by
  rw [pow_two, Complex.mul_im, omega220_re220, omega220_im220]
  ring

/-- **Cube-root classification (Phase 225):** every `z ∈ ℂ` with `z³ = 1` is
`1`, `ω` or `ω²`, for `ω = omega220`.  From
`(z−1)(z²+z+1) = z³−1` and `(z−ω)(z−ω²) = z²+z+1`
(using `ω²+ω+1 = 0` and `ω³ = 1`). -/
theorem cube_cases225 {z : ℂ} (hz : z ^ 3 = 1) :
    z = 1 ∨ z = omega220 ∨ z = omega220 ^ 2 := by
  have hωsum : omega220 ^ 2 + omega220 + 1 = 0 := by
    have hfact : (omega220 - 1) * (omega220 ^ 2 + omega220 + 1) = 0 := by
      have h : (omega220 - 1) * (omega220 ^ 2 + omega220 + 1) =
          omega220 ^ 3 - 1 := by ring
      rw [h, omega220_pow_three220, sub_self]
    rcases mul_eq_zero.mp hfact with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) omega220_ne_one220
    · exact h1
  have hfactz : (z - 1) * (z ^ 2 + z + 1) = 0 := by
    have h : (z - 1) * (z ^ 2 + z + 1) = z ^ 3 - 1 := by ring
    rw [h, hz, sub_self]
  rcases mul_eq_zero.mp hfactz with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · have hfactor : (z - omega220) * (z - omega220 ^ 2) = 0 := by
      have heq : (z - omega220) * (z - omega220 ^ 2) = z ^ 2 + z + 1 := by
        linear_combination (-z) * hωsum + omega220_pow_three220
      rw [heq, h1]
    rcases mul_eq_zero.mp hfactor with h2 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h2))

/-- **Fiber count at `ℓ = 3`, `a = 4` (Phase 225):** `N_v = #{p ∈ AP₃(X) :
z_p = v}`. -/
noncomputable def cubeCount225 (X : ℕ) (k : ℤ) (v : ℂ) : ℕ :=
  ((apFinset169 X 3 (E4' 3 k)).filter
    (fun p => powResidueVal169 p 3 (4 : ℤ) = v)).card

/-- Every value on the `ℓ = 3`, `a = 4` AP finset lies in `{1, ω, ω²}`. -/
theorem cube_mapsTo225 {X : ℕ} {k : ℤ} :
    ∀ p ∈ apFinset169 X 3 (E4' 3 k),
      powResidueVal169 p 3 (4 : ℤ) ∈
        ({1, omega220, omega220 ^ 2} : Finset ℂ) := by
  intro p hp
  rcases cube_cases225 (powResidueVal169_four_three_pow_three225 hp) with
    h | h | h <;> simp [h]

/-- Sum over the three-element finset `{1, ω, ω²}` (Phase 225 helper). -/
theorem sum_cube_finset225 {M : Type*} [AddCommMonoid M] (f : ℂ → M) :
    (∑ v ∈ ({1, omega220, omega220 ^ 2} : Finset ℂ), f v) =
      f 1 + f omega220 + f (omega220 ^ 2) := by
  have h1 : (1 : ℂ) ∉ ({omega220, omega220 ^ 2} : Finset ℂ) := by
    simp [show (1 : ℂ) ≠ omega220 from Ne.symm omega220_ne_one220,
      show (1 : ℂ) ≠ omega220 ^ 2 from Ne.symm omega220_sq_ne_one225]
  have h2 : omega220 ∉ ({omega220 ^ 2} : Finset ℂ) := by
    simp [show omega220 ≠ omega220 ^ 2 from Ne.symm omega220_sq_ne_omega220225]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]

/-- **AP count split (Phase 225):** `N = N₁ + N_ω + N_{ω²}` at `ℓ = 3`,
`a = 4`. -/
theorem apFinset169_three_card_eq225 {X : ℕ} {k : ℤ} :
    (apFinset169 X 3 (E4' 3 k)).card =
      cubeCount225 X k 1 + cubeCount225 X k omega220 +
        cubeCount225 X k (omega220 ^ 2) := by
  have hmaps : (↑(apFinset169 X 3 (E4' 3 k)) : Set ℕ).MapsTo
      (fun p => powResidueVal169 p 3 (4 : ℤ))
      (↑({1, omega220, omega220 ^ 2} : Finset ℂ) : Set ℂ) := by
    intro p hp
    exact cube_mapsTo225 p (Finset.mem_coe.mp hp)
  have h := Finset.card_eq_sum_card_fiberwise (s := apFinset169 X 3 (E4' 3 k))
    (t := ({1, omega220, omega220 ^ 2} : Finset ℂ))
    (f := fun p => powResidueVal169 p 3 (4 : ℤ)) hmaps
  rw [sum_cube_finset225] at h
  exact h

/-- **Generic fiber formula for equal pairs (Phase 225):** for `f` taking
values in `T` on `S`, `#{p,p' ∈ S : f p = f p'} = ∑_{v∈T} (fiber_v)²` in `ℝ`.
Proof: indicator double sum, group the outer sum by fibers. -/
theorem equalPairs_fiber_sq225 {S : Finset ℕ} {f : ℕ → ℂ} {T : Finset ℂ}
    (hf : ∀ p ∈ S, f p ∈ T) :
    (((S ×ˢ S).filter (fun pq => f pq.1 = f pq.2)).card : ℝ) =
      ∑ v ∈ T, (((S.filter (fun p => f p = v)).card : ℝ)) ^ 2 := by
  have hind : (((S ×ˢ S).filter (fun pq => f pq.1 = f pq.2)).card : ℝ) =
      ∑ p ∈ S, ∑ p' ∈ S, (if f p = f p' then (1 : ℝ) else 0) := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
    simp
  rw [hind]
  have hinner : ∀ p ∈ S,
      (∑ p' ∈ S, (if f p = f p' then (1 : ℝ) else 0)) =
        (((S.filter (fun p' => f p' = f p)).card : ℝ)) := by
    intro p _
    have hfil : S.filter (fun p' => f p = f p') =
        S.filter (fun p' => f p' = f p) := by
      apply Finset.filter_congr
      intro p' _
      exact eq_comm
    rw [← Finset.sum_filter, hfil]
    simp
  rw [Finset.sum_congr rfl hinner]
  have hgroup := (Finset.sum_fiberwise_of_maps_to hf
    (fun p => (((S.filter (fun p' => f p' = f p)).card : ℝ)))).symm
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro v _
  have hterm : ∀ p ∈ S.filter (fun p => f p = v),
      (((S.filter (fun p' => f p' = f p)).card : ℝ)) =
        (((S.filter (fun p' => f p' = v)).card : ℝ)) := by
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Equal-pair fiber formula at `ℓ = 3` (Phase 225):**
`EP₃ = N₁² + N_ω² + N_{ω²}²` in `ℝ`. -/
theorem equalPairs_three_eq225 {X : ℕ} {k : ℤ} :
    (equalPairs221 X 3 (4 : ℤ) (E4' 3 k) : ℝ) =
      (cubeCount225 X k 1 : ℝ) ^ 2 + (cubeCount225 X k omega220 : ℝ) ^ 2 +
        (cubeCount225 X k (omega220 ^ 2) : ℝ) ^ 2 := by
  unfold equalPairs221 cubeCount225
  rw [equalPairs_fiber_sq225 (f := fun p => powResidueVal169 p 3 (4 : ℤ))
    cube_mapsTo225, sum_cube_finset225]

/-! ## 3. Principal term, cube difference, and the centered reduction -/

/-- **Cube difference (Phase 225):** `D = N_ω − N_{ω²}` (real cast).  This is
the Hecke/cubic character-sum quantity: `Im S₁ = (√3/2)·D` below. -/
noncomputable def cubeDiff225 (X : ℕ) (k : ℤ) : ℝ :=
  (cubeCount225 X k omega220 : ℝ) - (cubeCount225 X k (omega220 ^ 2) : ℝ)

/-- **Principal term at `ℓ = 3` (Phase 225):** `N₁² + (N−N₁)²/2`, the
choice-insensitive (spec-determined) part of `EP₃`; the remaining part is
`D²/2`.  Heuristically `~ X²/(12(logX)²)` (proved scaled limit in §4). -/
noncomputable def cubePrincipal225 (X : ℕ) (k : ℤ) : ℝ :=
  (cubeCount225 X k 1 : ℝ) ^ 2 +
    (((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
      (cubeCount225 X k 1 : ℝ)) ^ 2 / 2

/-- Real-cast AP split at `ℓ = 3`: `N = N₁ + N_ω + N_{ω²}`. -/
theorem apFinset169_three_card_cast225 {X : ℕ} {k : ℤ} :
    ((apFinset169 X 3 (E4' 3 k)).card : ℝ) =
      (cubeCount225 X k 1 : ℝ) + (cubeCount225 X k omega220 : ℝ) +
        (cubeCount225 X k (omega220 ^ 2) : ℝ) := by
  have h := apFinset169_three_card_eq225 (X := X) (k := k)
  exact_mod_cast h

/-- **Exact principal/difference split (Phase 225):**
`EP₃ = (N₁² + M²/2) + D²/2` with `M = N − N₁`, by
`N_ω² + N_{ω²}² = ((N_ω+N_{ω²})² + (N_ω−N_{ω²})²)/2`. -/
theorem equalPairs_three_eq_principal_add225 {X : ℕ} {k : ℤ} :
    (equalPairs221 X 3 (4 : ℤ) (E4' 3 k) : ℝ) =
      cubePrincipal225 X k + (cubeDiff225 X k) ^ 2 / 2 := by
  have hM : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
        (cubeCount225 X k 1 : ℝ) =
      (cubeCount225 X k omega220 : ℝ) +
        (cubeCount225 X k (omega220 ^ 2) : ℝ) := by
    have h := apFinset169_three_card_cast225 (X := X) (k := k)
    linarith
  rw [equalPairs_three_eq225]
  unfold cubePrincipal225 cubeDiff225
  rw [hM]
  ring

/-- Off-diagonal equal pairs at `ℓ = 3` as `EP₃ − N` (real cast), from
Phase 221's `equalPairs221_eq`. -/
theorem offDiag_three_cast225 {X : ℕ} {k : ℤ} :
    (offDiagPairs221 X 3 (4 : ℤ) (E4' 3 k) : ℝ) =
      (equalPairs221 X 3 (4 : ℤ) (E4' 3 k) : ℝ) -
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
  have h : (equalPairs221 X 3 (4 : ℤ) (E4' 3 k) : ℝ) =
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) +
        (offDiagPairs221 X 3 (4 : ℤ) (E4' 3 k) : ℝ) := by
    exact_mod_cast equalPairs221_eq (X := X) (ℓ := 3) (a := (4 : ℤ))
      (E := E4' 3 k)
  linarith

/-- **Centered excess identity (Phase 225):**
`6·OffEq₃ − 6·(principal − N) = 3D²`, the `2ℓ·OffEq` shape of
`EqualValuePairHyp222` at `ℓ = 3` with the principal term subtracted. -/
theorem offDiag_three_centered225 {X : ℕ} {k : ℤ} :
    6 * (offDiagPairs221 X 3 (4 : ℤ) (E4' 3 k) : ℝ) -
        6 * (cubePrincipal225 X k -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ)) =
      3 * (cubeDiff225 X k) ^ 2 := by
  rw [offDiag_three_cast225, equalPairs_three_eq_principal_add225]
  ring

/-- **Centered single-level equal-pair statement at `ℓ = 3` (Phase 225):**
the `EqualValuePairHyp222`-scale bound `6·OffEq₃ − 6·(principal − N) ≤
C·X²/(logX)^{A+1}` eventually.  The subtraction of the proved principal term
is essential for `A ≥ 2` (see file header); this is *not* the literal
`EqualValuePairHyp222`, which sums over `mediumRange221 X`. -/
def EqualPairThreeCentered225 (A : ℕ) (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X ≥ X0,
    6 * (offDiagPairs221 X 3 (4 : ℤ) (E4' 3 k) : ℝ) -
        6 * (cubePrincipal225 X k -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ)) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)

/-- **Cubic character-difference bound (Phase 225; open/named):** eventually
`D² ≤ C·X²/(logX)^{A+1}`, where `D = N_ω − N_{ω²}`.  Equivalently a scale
bound on `(Im S₁)²` (`cubicCharSumSmall225_iff_im225`).  This is the relative
equidistribution of `ω` vs `ω²` over `ℚ(ω)`, absent from the tree. -/
def CubicCharSumSmall225 (A : ℕ) (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X ≥ X0,
    (cubeDiff225 X k) ^ 2 ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)

/-- **Exact reduction at `ℓ = 3` (Phase 225, Tier A):** the centered
equal-pair statement at the `EqualValuePairHyp222` scale is *iff* the cubic
character-difference bound `CubicCharSumSmall225`, with constants differing
only by the factor `3` of `offDiag_three_centered225` (`6·OffEq − 6·(principal
− N) = 3D²`).  No unproved inputs: this is pure algebra from the fiber
formula. -/
theorem equalPair_three_reduced225 {A : ℕ} {k : ℤ} :
    EqualPairThreeCentered225 A k ↔ CubicCharSumSmall225 A k := by
  constructor
  · rintro ⟨C, hC, X0, hX⟩
    refine ⟨C, hC, X0, fun X hXge => ?_⟩
    have hid := offDiag_three_centered225 (X := X) (k := k)
    have hle := hX X hXge
    rw [hid] at hle
    have hnn : (0 : ℝ) ≤ (cubeDiff225 X k) ^ 2 := sq_nonneg _
    linarith
  · rintro ⟨C, hC, X0, hX⟩
    refine ⟨3 * C, by linarith, X0, fun X hXge => ?_⟩
    have hid := offDiag_three_centered225 (X := X) (k := k)
    have hle := hX X hXge
    rw [hid]
    have heq : (3 * C) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) =
        3 * (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)) := by ring
    rw [heq]
    linarith

/-- **The `j = 1` Kummer sum at `ℓ = 3` in fiber form (Phase 225):**
`S₁ = N₁ + N_ω·ω + N_{ω²}·ω²` in `ℂ`, by grouping the sum over fibers. -/
theorem kummerCharSum169_three_eq225 {X : ℕ} {k : ℤ} :
    kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 =
      (cubeCount225 X k 1 : ℂ) + (cubeCount225 X k omega220 : ℂ) * omega220 +
        (cubeCount225 X k (omega220 ^ 2) : ℂ) * omega220 ^ 2 := by
  have hgroup : (∑ p ∈ apFinset169 X 3 (E4' 3 k),
        powResidueVal169 p 3 (4 : ℤ)) =
      ∑ v ∈ ({1, omega220, omega220 ^ 2} : Finset ℂ),
        ∑ p ∈ (apFinset169 X 3 (E4' 3 k)).filter
          (fun p => powResidueVal169 p 3 (4 : ℤ) = v),
          powResidueVal169 p 3 (4 : ℤ) :=
    (Finset.sum_fiberwise_of_maps_to (cube_mapsTo225 (X := X) (k := k))
      (fun p => powResidueVal169 p 3 (4 : ℤ))).symm
  unfold kummerCharSum169 cubeCount225
  simp only [pow_one]
  rw [hgroup, sum_cube_finset225]
  congr 1
  · congr 1
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
        (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
      simp [Finset.sum_const, nsmul_eq_mul]
    · rw [Finset.sum_congr rfl (g := fun _ => omega220)
        (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
      simp [Finset.sum_const, nsmul_eq_mul]
  · rw [Finset.sum_congr rfl (g := fun _ => omega220 ^ 2)
      (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
    simp [Finset.sum_const, nsmul_eq_mul]

/-- **Hecke imaginary part (Phase 225):** `Im S₁ = (√3/2)·D`, since
`Im ω = √3/2`, `Im ω² = −√3/2`, `Im 1 = 0`.  Hence bounding `D` is exactly
bounding the imaginary (nonprincipal, choice-sensitive) part of the cubic
character sum; `Re S₁` is the choice-insensitive part treated in Phase 220. -/
theorem im_kummerCharSum169_three225 {X : ℕ} {k : ℤ} :
    (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im =
      (Real.sqrt 3 / 2) * cubeDiff225 X k := by
  rw [kummerCharSum169_three_eq225]
  unfold cubeDiff225
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, omega220_re220, omega220_im220, omega220_sq_re220,
    omega220_sq_im225]
  ring

/-- **Imaginary-part form of the cubic bound (Phase 225; open/named):**
eventually `(Im S₁)² ≤ C·X²/(logX)^{A+1}` at `ℓ = 3`, `a = 4`. -/
def CubicImSmall225 (A : ℕ) (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X ≥ X0,
    ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)

/-- **`CubicCharSumSmall225` iff its `Im S₁` form (Phase 225, Tier A):**
`(Im S₁)² = (3/4)D²`, so the two scale bounds are equivalent (constants
adjusted by `≤ 2` in one direction, using positivity of the scale for
`X ≥ 2`). -/
theorem cubicCharSumSmall225_iff_im225 {A : ℕ} {k : ℤ} :
    CubicCharSumSmall225 A k ↔ CubicImSmall225 A k := by
  have himsq : ∀ X : ℕ, ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 =
      (3 / 4 : ℝ) * (cubeDiff225 X k) ^ 2 := by
    intro X
    rw [im_kummerCharSum169_three225]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc ((Real.sqrt 3 / 2) * cubeDiff225 X k) ^ 2
        = ((Real.sqrt 3) ^ 2 / 4) * (cubeDiff225 X k) ^ 2 := by ring
      _ = (3 / 4 : ℝ) * (cubeDiff225 X k) ^ 2 := by rw [h3]
  constructor
  · rintro ⟨C, hC, X0, hX⟩
    refine ⟨C, hC, max X0 2, fun X hXge => ?_⟩
    have hX0 : X0 ≤ X := le_trans (le_max_left X0 2) hXge
    have h2 : 2 ≤ X := le_trans (le_max_right X0 2) hXge
    rw [himsq X]
    have hle := hX X hX0
    have hnn : (0 : ℝ) ≤ (cubeDiff225 X k) ^ 2 := sq_nonneg _
    have hscale : (0 : ℝ) ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
      have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      positivity
    linarith
  · rintro ⟨C, hC, X0, hX⟩
    refine ⟨2 * C, by linarith, max X0 2, fun X hXge => ?_⟩
    have hX0 : X0 ≤ X := le_trans (le_max_left X0 2) hXge
    have h2 : 2 ≤ X := le_trans (le_max_right X0 2) hXge
    have hle := hX X hX0
    rw [himsq X] at hle
    have hscale : (0 : ℝ) ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
      have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      positivity
    have heq : (2 * C) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) =
        2 * (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)) := by ring
    rw [heq]
    linarith

/-! ## 4. Density of the `z = 1` class and principal-term asymptotics (Tier B) -/

/-- **The `z = 1` fiber is the cubic-residue AP finset (Phase 225):**
`N₁(X) = #{p ∈ AP₃(X) : 2^((p−1)/3) = 1 in ZMod p}`, by spec clause 2
(`z = 1 ↔ 4^((p−1)/6) = 1`) and `four_pow_eq_cubic220`
(`4^((p−1)/6) = 2^((p−1)/3)` when `6 ∣ p−1`). -/
theorem cubeCount225_one_eq_card225 {X : ℕ} {k : ℤ} :
    cubeCount225 X k 1 = (cubicResidueAPFinset220 X k).card := by
  unfold cubeCount225 cubicResidueAPFinset220
  congr 1
  apply Finset.filter_congr
  intro p hp
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha : ((4 : ℤ) : ZMod p) ≠ 0 :=
    four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE
  have hspec := (powResidueVal169_spec p 3 (4 : ℤ) (by norm_num)
    hpprime hdvd ha).2.1
  have h6 : 6 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨c, by omega⟩
  show powResidueVal169 p 3 (4 : ℤ) = 1 ↔ cubicResidueTwo220 p
  rw [hspec]
  unfold cubicResidueTwo220
  have hcast : (((4 : ℤ)) : ZMod p) = (4 : ZMod p) := by norm_num
  rw [hcast]
  show (4 : ZMod p) ^ ((p - 1) / 6) = 1 ↔ (2 : ZMod p) ^ ((p - 1) / 3) = 1
  rw [four_pow_eq_cubic220 h6]

/-- **Density of the `z = 1` class (Phase 225, Tier B):**
`N₁·logX/X → 1/6`, from Phase 220 Cubic's fixed-field PIT split density
`tendsto_cubicResidueAP220` (density `1/6` at `M4 3 k = ℚ(ω,∛2)`; no rate). -/
theorem tendsto_cubeCount_one225 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (cubeCount225 X k 1 : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) := by
  have heq : (fun X : ℕ => (cubeCount225 X k 1 : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) =
      (fun X : ℕ => ((cubicResidueAPFinset220 X k).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) := by
    funext X
    rw [cubeCount225_one_eq_card225]
  rw [heq]
  exact tendsto_cubicResidueAP220 hk

/-- **Density of the nonprincipal classes lumped (Phase 225, Tier B):**
`(N − N₁)·logX/X → 1/2 − 1/6 = 1/3`, from the AP density
`tendsto_apFinset169_three170` minus `N₁`.  I.e.
`(N_ω + N_{ω²})·logX/X → 1/3`; the split between `N_ω` and `N_{ω²}` is
exactly `D`, not determined by fixed-field PIT over `ℚ`. -/
theorem tendsto_cubeNonprincipal225 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
          (cubeCount225 X k 1 : ℝ)) * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 3)) := by
  have hlim := (tendsto_apFinset169_three170 hk).sub
    (tendsto_cubeCount_one225 hk)
  rw [show (1 / 2 : ℝ) - 1 / 6 = 1 / 3 by norm_num] at hlim
  refine hlim.congr (fun X => ?_)
  ring

/-- **Principal-term asymptotics (Phase 225, Tier B):**
`principal·(logX)²/X² → (1/6)² + (1/3)²/2 = 1/12`, i.e.
`principal ~ X²/(12·(logX)²)`.  Hence by
`equalPairs_three_eq_principal_add225`, `EP₃ = X²/(12(logX)²)·(1+o(1))
+ D²/2`: the full asymptotic `EP₃ ~ X²/(12(logX)²)` holds iff
`D = o(X/logX)`, the unproved Hecke equidistribution. -/
theorem tendsto_cubePrincipal_scaled225 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => cubePrincipal225 X k * (Real.log (X : ℝ)) ^ 2 /
        (X : ℝ) ^ 2)
      Filter.atTop (𝓝 (1 / 12)) := by
  have hlim := ((tendsto_cubeCount_one225 hk).pow 2).add
    (((tendsto_cubeNonprincipal225 hk).pow 2).div_const 2)
  rw [show ((1 / 6 : ℝ)) ^ 2 + ((1 / 3 : ℝ)) ^ 2 / 2 = 1 / 12 by norm_num]
    at hlim
  have hev : (fun X : ℕ => cubePrincipal225 X k * (Real.log (X : ℝ)) ^ 2 /
        (X : ℝ) ^ 2) =ᶠ[Filter.atTop]
      (fun X : ℕ => ((cubeCount225 X k 1 : ℝ) * Real.log (X : ℝ) /
          (X : ℝ)) ^ 2 +
        ((((apFinset169 X 3 (E4' 3 k)).card : ℝ) -
          (cubeCount225 X k 1 : ℝ)) * Real.log (X : ℝ) / (X : ℝ)) ^ 2 / 2) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with X hX2
    have hXne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    unfold cubePrincipal225
    field_simp
  exact Filter.Tendsto.congr' hev.symm hlim

/-- **Principal term lower bound (Phase 225, Tier B):** eventually
`principal ≥ (1/24)·X²/(logX)²`.  In particular the uncentered `ℓ = 3`
equal-pair term `6·OffEq₃ ≥ 6·(principal − N)` has principal part at the
`X²/(logX)²` scale, exceeding the `EqualValuePairHyp222` target scale
`X²/(logX)^{A+1}` by the factor `(logX)^{A-1}` for `A ≥ 2` — the structural
obstruction of `TRUTH_GATE.md` §3 — which is why
`equalPair_three_reduced225` is stated after centering. -/
theorem cubePrincipal_lower_eventually225 {k : ℤ} (hk : k ≠ 0) :
    ∃ X0 : ℕ, ∀ X ≥ X0,
      (1 / 24 : ℝ) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 ≤
        cubePrincipal225 X k := by
  have hlim := tendsto_cubePrincipal_scaled225 hk
  have hev := hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 24 : ℝ) < 1 / 12))
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max X1 2, fun X hX => ?_⟩
  have hX1X : X1 ≤ X := le_trans (le_max_left X1 2) hX
  have hX2 : 2 ≤ X := le_trans (le_max_right X1 2) hX
  have hs : (1 / 24 : ℝ) < cubePrincipal225 X k *
      (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2 := hX1 X hX1X
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  rw [div_le_iff₀ (pow_pos hlogpos 2)]
  have hlt : (1 / 24 : ℝ) * (X : ℝ) ^ 2 <
      cubePrincipal225 X k * (Real.log (X : ℝ)) ^ 2 :=
    (lt_div_iff₀ (pow_pos hXpos 2)).mp hs
  linarith [hlt.le]

end ProofGen.Erdos479
