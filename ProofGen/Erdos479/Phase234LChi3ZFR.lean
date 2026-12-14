module

public import ProofGen.Erdos479.Phase233bXiChiUncond
public import ProofGen.Erdos479.Phase232StitchZetaOmega

/-!
# Erdős Problem 479: Phase 234 — end-to-end assembly of the `ℓ = 3`
# `1/log` zero-free regions (`L(s, χ₃)` and `ζ_{ℚ(ω)}`)

## The chain (all earlier links proved)

For `χ₃ = chi3Dir226` (the quadratic character mod 3), `L₃ = L(s, χ₃)` and
`Ξχ = XiChi231` (the completed `Ξ`-function of Phase 231):

1. **Relative PIT (Phase 230).** The additive 3-4-1 for `L₃`, the `σ`-term
   and the third slot for the principal companion `L₀ = (1-3^{-s})ζ` are
   proved there. The single missing input is the principal part
   `PrincipalPartChi230 Kc`, i.e. the Hadamard partial-fraction output at a
   zero of `L₃` (`Phase230RelativePIT.lean:613`).
2. **Hadamard package (Phase 231).** `Ξχ` is entire with the symmetric
   functional equation `Ξχ(1-s) = Ξχ(s)`. `HadamardXiChi231` names its
   partial fractions and `HadamardRest231` adds the rest bound; Phase 231
   proves `HadamardRest231 → ∃ Kc ≥ 0, PrincipalPartChi230 Kc`
   (`principalPartChi230_of_hadamard231`).
3. **Stitch (Phase 232).** On `Re s > 1/2`,
   `zetaExtension ℚ(ω) κ s = ζ₁(s)·L₃(s)` (Phase 230
   `zetaExtension_three_eq230`), and the `1/log` width for the continuation
   follows from `HadamardRest231` alone, the `ζ` factor being Phase 219's
   unconditional sharp width (`exists_zetaOmega_ne_zero_log_width232_of_hadamardRest`).
4. **Strip bound and entire-log step (Phases 232/233/233b).**
   `StripBoundL231` is proved (`stripBoundL231_proved232`), hence the Jensen
   zero count, the weighted canonical product and the entire-log
   factorisation are unconditional:
   `XiChiEntireLogFactorization232` (`xiChiEntireLogFactorization232_uncond233`,
   Phase 233b; this file restates it as §1
   `xiChiEntireLogFactorization232_uncond234`).

## What remains for full unconditionality

The single named input of the Phase 234 headlines is `HadamardRest231`
(§1 audit `hadamardRest231_audit234`). Of the two factorisation inputs of
Phase 232 (`XiChiEntireLogFactorization232`, `XiChiAffineFactorization232`),
the entire-log one is now unconditional; the only unproved factorisation
input feeding `HadamardXiChi231` is the **affine factorisation**
`XiChiAffineFactorization232` (`Ξχ = exp(a + b·z)·P_w`), and the rest bound
is the Phase 196-type estimate on the zero sum and digamma term. A sibling
phase (`Phase234XiChiAffine.lean`) targets the affine step; it is not
imported here and no claim about it is made. §4 records the exact remaining
implication as a documented stub.

## Tiers

* **Tier A (proved, conditional on the named `HadamardRest231`):** §2
  `exists_Lchi3_zfr_log_width234`, §3 `exists_zetaOmega_ne_zero_log_width234`
  and the assembled `exists_zetaOmega_ne_zero_log_width234_combined`, plus
  the §1 audit and the unconditional sharp `ζ` width.
* **Tier B:** `HadamardRest231` itself (OPEN, named in Phase 231).
* **Tier C:** this header.

No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open scoped NumberField Topology

/-! ## 1. Named-input audit: what Phase 233b removes, what remains -/

/-- **The entire-log factorisation is unconditional (Phase 234 wrap of
Phase 233b):** `XiChiEntireLogFactorization232` is no longer a named input of
the assembly. -/
theorem xiChiEntireLogFactorization232_uncond234 : XiChiEntireLogFactorization232 :=
  xiChiEntireLogFactorization232_uncond233

/-- **Named-input audit (Phase 234):** `HadamardRest231` yields both the
Hadamard partial fractions for `Ξχ` and the Phase 230 principal part; this is
the single named input consumed by the headlines of §2–§3. -/
theorem hadamardRest231_audit234 (hH : HadamardRest231) :
    HadamardXiChi231 ∧ ∃ Kc : ℝ, 0 ≤ Kc ∧ PrincipalPartChi230 Kc :=
  ⟨hadamardXiChi231_of_hadamardRest231 hH, principalPartChi230_of_hadamard231 hH⟩

/-! ## 2. The `1/log` zero-free region for `L(s, χ₃)` -/

/-- **`1/log` zero-free region for `L(s, χ₃)` (Phase 234, conditional on
`HadamardRest231`):** there is `c > 0` with `L(s,χ₃) ≠ 0` for `|Im s| ≥ 2`
and `Re s ≥ 1 - c/log(|Im s|+2)`. Chain: `HadamardRest231` ⇒ principal part
(§1) ⇒ Phase 230 `exists_Lchi3_zfr_of_principal230`. -/
theorem exists_Lchi3_zfr_log_width234 (hH : HadamardRest231) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_Lchi3_ne_zero_log_width232_of_hadamardRest hH
  exact ⟨c, hc, fun s ht hreg => h ht hreg⟩

/-! ## 3. The stitched `1/log` region for `ζ_{ℚ(ω)}` -/

/-- **Unconditional sharp width for `ζ` (Phase 234 wrap of Phase 219):** the
`ζ` factor of the stitch needs no named input. -/
theorem sharpWidth_riemannZeta234 : ∃ c2 : ℝ, 0 < c2 ∧ SharpWidth173 c2 :=
  exists_sharpWidth173_unconditional219

/-- **Stitched `1/log` zero-free region for the continued `ζ_{ℚ(ω)}` (Phase
234, conditional on `HadamardRest231`):** there are `c > 0`, `κ > 0` with
`zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0` for `|Im s| ≥ 2`,
`Re s ≥ 1 - c/log(|Im s|+2)`. Chain: §1 principal part + Phase 219 sharp
width for `ζ` + `zetaExtension = ζ₁·L(χ₃)` on `Re > 1/2`. -/
theorem exists_zetaOmega_ne_zero_log_width234 (hH : HadamardRest231) :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 :=
  exists_zetaOmega_ne_zero_log_width232_of_hadamardRest hH

/-- **The assembled chain (Phase 234):** sharp `ζ` (unconditional), the
`L(χ₃)` width and the `ζ_{ℚ(ω)}` width, all from the single named
`HadamardRest231`. -/
theorem exists_zetaOmega_ne_zero_log_width234_combined (hH : HadamardRest231) :
    (∃ c2 : ℝ, 0 < c2 ∧ SharpWidth173 c2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0) :=
  ⟨sharpWidth_riemannZeta234, exists_Lchi3_zfr_log_width234 hH,
    exists_zetaOmega_ne_zero_log_width234 hH⟩

/-! ## 4. Stub for the affine step (for later)

`XiChiAffineFactorization232` (Phase 232 §5) is the remaining unproved
factorisation input. The definitions below record the exact implication to be
proved (by a later phase or the sibling `Phase234XiChiAffine.lean`) without
asserting it. -/

/-- **The remaining implication for full unconditionality (Phase 234 stub,
not proved):** the affine factorisation implies the Hadamard rest bound. -/
def XiChiAffineImpliesRest234 : Prop := XiChiAffineFactorization232 → HadamardRest231

/-- **One-line corollary stub (for later):** once the affine step lands
(`XiChiAffineImpliesRest234`), the `ζ_{ℚ(ω)}` width is unconditional. -/
theorem exists_zetaOmega_ne_zero_log_width234_of_affine
    (h : XiChiAffineImpliesRest234) (hAff : XiChiAffineFactorization232) :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 :=
  exists_zetaOmega_ne_zero_log_width234 (h hAff)

end ProofGen.Erdos479
