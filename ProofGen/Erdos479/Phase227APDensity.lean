module

public import ProofGen.Erdos479.Phase164UniformBT
public import ProofGen.Erdos479.Phase219LogPrincipal
public import ProofGen.Erdos479.Phase176PiPsiConv
public import ProofGen.Erdos479.Phase219APDevSmall
public import ProofGen.Erdos479.Phase200PsiRateWired
public import ProofGen.Erdos479.Phase178PsiRateSharp
public import ProofGen.Erdos479.Phase183APDevSmall
public import ProofGen.Erdos479.Phase174ConductorGroup

/-!
# Erdős Problem 479: Phase 227 — uniform AP-density upper bound at modulus `2ℓ`

## Target and the Phase 226 blocker

Phase 226 (`Phase226KChiSq.lean:92–99,636–656`) records that even the
*unproved* uniform AP-density bound `N_ℓ ≤ C·X/(ℓ·log X)` on
`levelRange169 X` (`3 ≤ ℓ`, `ℓ ≤ √X·log X`) would only give
`∑ Harm, ∑ OffEq = O(X²/(log X)²)`, still `√X·(log X)⁴` above the dyadic
target scale; the centered cancellation there remains the core.  This
phase attacks the density bound itself:

```
N_ℓ := #(apFinset169 X ℓ E)  ≤  C · X / ((ℓ−1)·log X),
```

the true main-term shape, since `φ(2ℓ) = ℓ−1` for odd prime `ℓ`
(`totient_two_mul_prime172`, Phase 172).  Here `apFinset169 X ℓ E` is the
set of primes `p ≤ X`, `p ∉ E`, `2ℓ ∣ p−1` (Phase 169), i.e. essentially
`π(X; 2ℓ, 1)` minus the exception finset (Phase 183).

## The reduction that works (Tier A, §1)

The composite modulus `2ℓ` is not needed: by monotonicity of both
counting functions under coarsening the modulus,

```
#(apFinset169 X ℓ E) ≤ π(X; 2ℓ, 1) ≤ π(X; ℓ, 1),
```

because `p ≡ 1 [MOD 2ℓ]` implies `p ≡ 1 [MOD ℓ]` and `Λ ≥ 0`
(`apFinset169_card_le_piAP_prime227`, and the `ψ` analogue
`psiAP_two_mul_one_le227`: `ψ(X; 2ℓ, 1) ≤ ψ(X; ℓ, 1)`).  The prime modulus
`ℓ` is exactly where Phase 135/164 operate.  (Phase 174's conductor
grouping at `2ℓ` collapses to conductors `1` and `ℓ` for the same reason
— no primitive characters mod `2ℓ`, Phase 219APDevSmall — but the
monotonicity above is elementary and avoids characters entirely.)

## What is proved unconditionally (Tier A, §2)

* The explicit three-term bound in the range `ℓ² ≤ X`
  (`apCard_le_three_term227`): Phase 164's cleaned prime bound
  `piAP_le_prime_of_sq_le164` transported along §1:

  ```
  N_ℓ ≤ √X + 24X/((ℓ−1)·log X) + 28X/(√(ℓ−1)·√(log X)).
  ```

* The loss is quantified exactly (`loss_eq227`, `apCard_le_factor227`):
  in the range `(ℓ−1)·log X ≤ √X` the `√X` term is absorbed by the main
  term, but the third term is
  `(28·√(ℓ−1)·√(log X)) · (X/((ℓ−1)·log X))`, so

  ```
  N_ℓ ≤ (25 + 28·√(ℓ−1)·√(log X)) · X/((ℓ−1)·log X).
  ```

  The factor `28·√((ℓ−1)·log X)` is unbounded as `ℓ → √X` (it is
  `≍ X^{1/4}·√(log X)` there, matching the task estimate: the third term
  is `28·X^{3/4}/√(log X)` against a target main term of order
  `√X/log X`).  Hence **no uniform constant `C` is obtained
  unconditionally**; this is the `√φ(q)·√(log X)` loss of Phase 135
  (its header: the averaged mean bound loses exactly this factor against
  per-modulus Brun–Titchmarsh), not a defect of the assembly.
* The all-range trivial bounds (`apCard_le_trivial227`):
  `N_ℓ ≤ X/(2ℓ) + 1` (Phase 172) and `N_ℓ ≤ √X + 24X/log X`
  (Phase 135 `piAP_le_trivial`).  For `ℓ > √X` the first is the better
  one; neither has the `1/log X` density at the `ℓ⁻¹` scale.

## Conditional Brun–Titchmarsh (Tier B, §§3–4)

* §3 restates Phase 164's conditional prime-modulus BT at `q = ℓ`
  (`UniformPsiMeanHyp164`, the single-modulus mean bound
  `∑_{χ≠1}‖ψ(X,χ)‖² ≤ C·X²/φ(q)`) and transports it to `N_ℓ` by §1
  (`apCard_le_of_uniformPsiMeanHyp164Ex227`): under
  `∃ C ≥ 0, UniformPsiMeanHyp164 C` there is `C'` with
  `N_ℓ ≤ C'·X/((ℓ−1)·log X)` whenever `ℓ² ≤ X` and
  `(ℓ−1)·log X ≤ √X`.  The sufficient condition `ℓ·log X ≤ √X`
  (in particular `ℓ ≤ √X/(log X)²` certainly suffices after adjusting
  constants in the range check) implies both range hypotheses
  (`range227_of_mul_log_le`).  Note the range does **not** cover the top
  tranche `√X/log X ≲ ℓ ≤ √X·log X` of `levelRange169`: there `ℓ² ≤ X`
  already fails.
* §4 names the missing full-range input directly:
  `SelbergAPUpper227 C`, the upper-bound-sieve statement
  `π(X; 2ℓ, 1) ≤ C·X/((ℓ−1)·log X)` for all prime `3 ≤ ℓ ≤ √X·log X`.
  From it, `N_ℓ ≤ C·X/((ℓ−1)·log X)` on the whole level range
  (`apCard_le_of_selberg227`), and after the elementary conversion
  `(ℓ−1)⁻¹ ≤ 2ℓ⁻¹` the exact density hypothesis consumed by Phase 226
  (`hdens` in `sum_harm_offEq_le_of_apDensity226`):
  `N_ℓ ≤ C'·X/(ℓ·log X)` for `ℓ ∈ levelRange169 X`
  (`apDensity_of_selbergEx227`, §4).  This input is **assumed, not
  proved**: the Selberg upper-bound sieve for APs is absent from Mathlib
  and from all previous phases (Phase 135 header, Phase 164 header
  item 3), and §2 shows the character-sum route in-tree loses
  `√φ·√log` against it.

## Why `SharpWidth173` does not give the density bound (Tier C, §5)

* `exists_sharpWidth173_unconditional219` is unconditional — but it is a
  zero-free region for `ζ` alone (`SharpWidth173`, Phase 178).  The
  `ψ`-rate wiring consumes it only together with three further named
  inputs: `LogDerivBound177` (Borel–Carathéodory log-derivative bound,
  Phase 177:389–396, *not* proved), `SmallLogDerivHyp178` (compact-strip
  log-derivative bound) and `PerronRectHyp178` (contour identity)
  (`psiRate_of_sharp178`, Phase 178; restated as `psiRate_of_sharp227`).
  The alternative Phase 200 wiring needs `VerticalLogDerivBound199`,
  `SmallStripZeroFree200`, `HorizontalEdgeBound200`
  (`psiRate_of_named227`).  Neither wiring is discharged by
  `SharpWidth173`; the available unconditional log-derivative bounds are
  at `σ ≥ 1`-type slots (`exists_neg_logDeriv_zeta_le`,
  `exists_reLogDerivBound183_219`), not the strip bound `LogDerivBound177`.
* Even `psiRate173` (the *plain*, modulus-1 rate) would not give a
  per-`ℓ` AP density bound: Phase 219APDevSmall's endpoint deviation
  (`psiAP_two_mul_prime_dev219`, restated in §5) leaves the primitive
  term `primT219 X ℓ = (Σ_{ψ prim mod ℓ}‖ψ(X,ψ)‖)/(ℓ−1)`, and the graded
  form needs its argument-domination (`EndpointDomination219 primT219`,
  Phase 219APDevSmall:651–665), which neither `BVChi166` (averaged,
  endpoint) nor `psiRate173` supplies.  A uniform bound
  `primT219 X ℓ ≪ X/((ℓ−1)·log²X)` per prime `ℓ` up to `√X·log X` is
  GRH/BV-strength for the individual modulus — the same missing input as
  `UniformPsiMeanHyp164`/`SelbergAPUpper227` in analytic form.
* The π↔ψ conversion itself is complete (Phase 176) and is restated in
  §5 (`apCard_le_of_psiDev227`): under `PsiAPDevBound175 X (2ℓ) 1 E`,
  `N_ℓ ≤ X/((ℓ−1)·log X) + E/log X + E/log 2 + 4X/(log X)² + 11√X`.
  The conversion is not the blocker; the deviation bound `E` at the
  `(log X)⁻²` scale, uniformly in `ℓ`, is.

## Tier summary

* Tier A: §1 monotonicity reductions; §2 three-term bound, exact loss
  factor, trivial bounds; §5 conversion implication; `SharpWidth173`
  exists unconditionally (for `ζ` only).
* Tier B (conditional, named): §3 from `UniformPsiMeanHyp164` in the
  range `ℓ·log X ≤ √X`; §4 from `SelbergAPUpper227` on the full level
  range, including the exact Phase 226 `hdens` form.
* Open: the unconditional uniform bound `N_ℓ ≤ C·X/((ℓ−1)·log X)` for
  `ℓ ≤ √X·log X`.  Blockers: Selberg sieve absent; `√φ·√log` loss in
  Phase 135/164; `psiRate173` wiring needs `LogDerivBound177` +
  `SmallLogDerivHyp178` + `PerronRectHyp178` (or the Phase 200 triple);
  AP deviation needs per-`ℓ` control of `primT219`.  Erdős 479 remains
  open; no infinitude is claimed here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Monotonicity: `N_ℓ ≤ π(X; 2ℓ, 1) ≤ π(X; ℓ, 1)` (Tier A) -/

/-- **AP count ≤ `π(X; 2ℓ, 1)` (Phase 227):** `apFinset169 X ℓ E` is
`π(X; 2ℓ, 1)` minus `E` (Phase 183), hence its card is at most
`π(X; 2ℓ, 1)`. -/
theorem apFinset169_card_le_piAP_two_mul227 {X ℓ : ℕ} (hℓ : ℓ.Prime)
    (E : Finset ℕ) :
    ((apFinset169 X ℓ E).card : ℝ) ≤ (piAP X (2 * ℓ) 1 : ℝ) := by
  have heq := apFinset169_eq_piAP_sdiff183 (X := X) (ℓ := ℓ) hℓ E
  have hpi : piAP X (2 * ℓ) 1 =
      ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 2 * ℓ])).card := rfl
  have h1 : (apFinset169 X ℓ E).card ≤ piAP X (2 * ℓ) 1 := by
    rw [hpi, heq]
    exact Finset.card_le_card Finset.sdiff_subset
  exact_mod_cast h1

/-- **Modulus coarsening for `π` (Phase 227):** `π(X; 2ℓ, 1) ≤ π(X; ℓ, 1)`,
since `p ≡ 1 [MOD 2ℓ]` implies `p ≡ 1 [MOD ℓ]` (`ℓ ∣ 2ℓ`).  This is the
step that lets the prime-modulus bounds of Phases 135/164 (modulus `ℓ`)
control the composite-modulus count at `2ℓ` without any character theory. -/
theorem piAP_two_mul_one_le_piAP_prime227 {X ℓ : ℕ} :
    piAP X (2 * ℓ) 1 ≤ piAP X ℓ 1 := by
  unfold piAP
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  refine ⟨hp.1, hp.2.1, ?_⟩
  have h1p : 1 ≤ p := by have := hp.2.1.two_le; omega
  have hdvd : 2 * ℓ ∣ p - 1 := (Nat.modEq_iff_dvd' h1p).mp hp.2.2.symm
  have hdvdℓ : ℓ ∣ p - 1 := dvd_trans ⟨2, by ring⟩ hdvd
  exact ((Nat.modEq_iff_dvd' h1p).mpr hdvdℓ).symm

/-- **AP count ≤ `π(X; ℓ, 1)` (Phase 227, Tier A):** the composite-modulus
count `N_ℓ` is bounded by the prime-modulus count at `ℓ`. -/
theorem apFinset169_card_le_piAP_prime227 {X ℓ : ℕ} (hℓ : ℓ.Prime)
    (E : Finset ℕ) :
    ((apFinset169 X ℓ E).card : ℝ) ≤ (piAP X ℓ 1 : ℝ) :=
  (apFinset169_card_le_piAP_two_mul227 hℓ E).trans
    (by exact_mod_cast piAP_two_mul_one_le_piAP_prime227)

/-- **Modulus coarsening for `ψ` (Phase 227):** `ψ(X; 2ℓ, 1) ≤ ψ(X; ℓ, 1)`,
same subset argument with `Λ ≥ 0`.  (Phase 174 reaches the analogous
reduction through conductor grouping; this is the elementary form.) -/
theorem psiAP_two_mul_one_le227 (X ℓ : ℕ) :
    psiAP X (2 * ℓ) 1 ≤ psiAP X ℓ 1 := by
  unfold psiAP
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have h1n : 1 ≤ n := hn.1.1
    have hdvd : 2 * ℓ ∣ n - 1 := (Nat.modEq_iff_dvd' h1n).mp hn.2.symm
    have hdvdℓ : ℓ ∣ n - 1 := dvd_trans ⟨2, by ring⟩ hdvd
    exact ((Nat.modEq_iff_dvd' h1n).mpr hdvdℓ).symm
  · intro n _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

/-! ## 2. Unconditional explicit bounds and the exact loss (Tier A) -/

/-- **Totient of a prime, as a real (Phase 227):** `(φ(ℓ) : ℝ) = ℓ − 1`. -/
theorem totient_prime_cast227 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (ℓ.totient : ℝ) = (ℓ : ℝ) - 1 := by
  rw [Nat.totient_prime hℓ, Nat.cast_sub hℓ.one_le, Nat.cast_one]

/-- **Three-term unconditional bound (Phase 227, Tier A):** for prime
`ℓ ≥ 3`, `2 ≤ X`, `ℓ² ≤ X`, any exception finset `E`:
`N_ℓ ≤ √X + 24X/((ℓ−1)·log X) + 28X/(√(ℓ−1)·√(log X))`.
This is Phase 164's `piAP_le_prime_of_sq_le164` at the prime modulus `ℓ`,
transported through `apFinset169_card_le_piAP_prime227`. -/
theorem apCard_le_three_term227 {X ℓ : ℕ} {E : Finset ℕ} (hℓ : ℓ.Prime)
    (_hℓ3 : 3 ≤ ℓ) (hX : 2 ≤ X) (hℓsq : (ℓ : ℝ) ^ 2 ≤ (X : ℝ)) :
    ((apFinset169 X ℓ E).card : ℝ) ≤ Real.sqrt (X : ℝ)
      + 24 * (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))
      + 28 * (X : ℝ) / (Real.sqrt ((ℓ : ℝ) - 1)
          * Real.sqrt (Real.log (X : ℝ))) := by
  have h164 := piAP_le_prime_of_sq_le164 (q := ℓ) (X := X) (a := 1) hℓ hX
    (Nat.coprime_one_left ℓ) hℓsq
  rw [totient_prime_cast227 hℓ] at h164
  exact (apFinset169_card_le_piAP_prime227 hℓ E).trans h164

/-- **All-range trivial bounds (Phase 227, Tier A):** for prime `ℓ`,
`2 ≤ X`: `N_ℓ ≤ X/(2ℓ) + 1` (Phase 172, no `log X` density) and
`N_ℓ ≤ √X + 24X/log X` (Phase 135 `piAP_le_trivial` at modulus `2ℓ`).
Neither is the density bound `C·X/((ℓ−1)·log X)` uniformly in `ℓ`. -/
theorem apCard_le_trivial227 {X ℓ : ℕ} {E : Finset ℕ} (hℓ : ℓ.Prime)
    (hX : 2 ≤ X) :
    ((apFinset169 X ℓ E).card : ℝ) ≤ (X : ℝ) / (2 * (ℓ : ℝ)) + 1 ∧
      ((apFinset169 X ℓ E).card : ℝ) ≤ Real.sqrt (X : ℝ)
        + 24 * (X : ℝ) / Real.log (X : ℝ) := by
  have h1 := apFinset169_card_le172 (X := X) (ℓ := ℓ) hℓ.pos E
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have htriv := piAP_le_trivial (X := X) (q := 2 * ℓ) (a := 1) hX
  have heq : (12 * (X : ℝ)) / ((1 / 2) * Real.log (X : ℝ))
      = 24 * (X : ℝ) / Real.log (X : ℝ) := by
    field_simp
    norm_num
  rw [heq] at htriv
  exact ⟨h1, (apFinset169_card_le_piAP_two_mul227 hℓ E).trans htriv⟩

/-- **Absorbing the `√X` split term (Phase 227):** if
`(ℓ−1)·log X ≤ √X` then `√X ≤ X/((ℓ−1)·log X)` (the Phase 164 range
argument, with `φ(ℓ) = ℓ−1`). -/
theorem sqrt_le_main227 {X ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hX : 2 ≤ X)
    (hrange : ((ℓ : ℝ) - 1) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ)) :
    Real.sqrt (X : ℝ) ≤ (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) := by
  have hφpos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    linarith
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [le_div_iff₀ (mul_pos hφpos hlogpos)]
  calc Real.sqrt (X : ℝ) * (((ℓ : ℝ) - 1) * Real.log (X : ℝ))
      ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
        mul_le_mul_of_nonneg_left hrange (Real.sqrt_nonneg _)
    _ = (X : ℝ) := Real.mul_self_sqrt (by positivity)

/-- **Exact loss factor (Phase 227):** the third term of
`apCard_le_three_term227` is `(28·√(ℓ−1)·√(log X))` times the BT main
term `X/((ℓ−1)·log X)`.  The factor is unbounded in `ℓ`, which is the
precise obstruction to a uniform constant in Tier A. -/
theorem loss_eq227 {X ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hX : 2 ≤ X) :
    28 * (X : ℝ) / (Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt (Real.log (X : ℝ)))
      = (28 * Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt (Real.log (X : ℝ)))
        * ((X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))) := by
  have ha : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    linarith
  have hb : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hs1 : Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt ((ℓ : ℝ) - 1)
      = (ℓ : ℝ) - 1 := Real.mul_self_sqrt ha.le
  have hs2 : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ))
      = Real.log (X : ℝ) := Real.mul_self_sqrt hb.le
  have hab : ((ℓ : ℝ) - 1) * Real.log (X : ℝ)
      = (Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt (Real.log (X : ℝ)))
        * (Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt (Real.log (X : ℝ))) := by
    have e1 : ((ℓ : ℝ) - 1) * Real.log (X : ℝ)
        = (Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt ((ℓ : ℝ) - 1))
          * (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ))) := by
      rw [hs1, hs2]
    rw [e1]; ring
  have hsne : Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt (Real.log (X : ℝ)) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr ha).ne' (Real.sqrt_pos.mpr hb).ne'
  rw [hab]
  field_simp

/-- **Quantified Tier-A bound (Phase 227):** in the range `ℓ² ≤ X` and
`(ℓ−1)·log X ≤ √X`, `N_ℓ ≤ F·X/((ℓ−1)·log X)` with the explicit
non-uniform constant `F = 25 + 28·√(ℓ−1)·√(log X)`.  Since `F → ∞` as
`ℓ, X` grow, this does not give the uniform density bound; it records
exactly how far the in-tree character-sum bound is from it. -/
theorem apCard_le_factor227 {X ℓ : ℕ} {E : Finset ℕ} (hℓ : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) (hX : 2 ≤ X) (hℓsq : (ℓ : ℝ) ^ 2 ≤ (X : ℝ))
    (hrange : ((ℓ : ℝ) - 1) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ)) :
    ((apFinset169 X ℓ E).card : ℝ)
      ≤ (25 + 28 * Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt (Real.log (X : ℝ)))
        * ((X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))) := by
  have hthree := apCard_le_three_term227 hℓ hℓ3 hX hℓsq (E := E)
  have hsqrt := sqrt_le_main227 hℓ3 hX hrange
  have hloss := loss_eq227 hℓ3 hX (X := X) (ℓ := ℓ)
  have h24 : 24 * (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))
      = 24 * ((X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))) := by ring
  have hexp : (25 + 28 * Real.sqrt ((ℓ : ℝ) - 1)
        * Real.sqrt (Real.log (X : ℝ)))
        * ((X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)))
      = (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))
        + 24 * ((X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)))
        + (28 * Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt (Real.log (X : ℝ)))
          * ((X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))) := by ring
  rw [hexp]
  linarith [hthree, hsqrt, hloss.le, h24.le]

/-! ## 3. Conditional BT from `UniformPsiMeanHyp164` (Tier B) -/

/-- **Conditional bound with the `√X` term retained (Phase 227, Tier B):**
under `UniformPsiMeanHyp164 C` (Phase 164: single prime-modulus mean
bound `∑_{χ≠1}‖ψ(X,χ)‖² ≤ C·X²/φ(q)` for `q² ≤ X`), for prime `ℓ`,
`2 ≤ X`, `ℓ² ≤ X`:
`N_ℓ ≤ √X + 2(12+√C)·X/((ℓ−1)·log X)`.  Phase 164's
`piAP_le_of_uniformPsiMeanHyp164` at `q = ℓ`, transported by §1. -/
theorem apCard_le_of_uniformPsiMeanHyp164227 {C : ℝ} (hC : 0 ≤ C)
    (hmean : UniformPsiMeanHyp164 C) {X ℓ : ℕ} {E : Finset ℕ}
    (hℓ : ℓ.Prime) (hX : 2 ≤ X) (hℓsq : (ℓ : ℝ) ^ 2 ≤ (X : ℝ)) :
    ((apFinset169 X ℓ E).card : ℝ) ≤ Real.sqrt (X : ℝ)
      + 2 * (12 + Real.sqrt C) * (X : ℝ)
        / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) := by
  have hpi := piAP_le_of_uniformPsiMeanHyp164 (q := ℓ) (X := X) (a := 1)
    hC hmean hℓ hX hℓsq (Nat.coprime_one_left ℓ)
  rw [totient_prime_cast227 hℓ] at hpi
  exact (apFinset169_card_le_piAP_prime227 hℓ E).trans hpi

/-- **Conditional uniform BT at modulus `2ℓ` (Phase 227, Tier B):** if
`UniformPsiMeanHyp164` holds for some `C ≥ 0` (Phase 164's named
single-modulus mean input, *not* proved in-tree), then there is `C'`
with `N_ℓ ≤ C'·X/((ℓ−1)·log X)` for all prime `ℓ ≥ 3`, `2 ≤ X`,
`ℓ² ≤ X`, `(ℓ−1)·log X ≤ √X`, and every exception finset `E`.  This is
Phase 164's `uniformBT_prime_of_uniformPsiMeanHyp164Ex` at `q = ℓ`
(the `√X` term absorbed by the range hypothesis), via §1.  The range
excludes the top tranche `ℓ ≳ √X/log X` of `levelRange169`. -/
theorem apCard_le_of_uniformPsiMeanHyp164Ex227
    (h : ∃ C : ℝ, 0 ≤ C ∧ UniformPsiMeanHyp164 C) :
    ∃ C' : ℝ, ∀ X ℓ : ℕ, ∀ E : Finset ℕ, ℓ.Prime → 3 ≤ ℓ → 2 ≤ X →
      (ℓ : ℝ) ^ 2 ≤ (X : ℝ) →
      ((ℓ : ℝ) - 1) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) →
      ((apFinset169 X ℓ E).card : ℝ)
        ≤ C' * (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) := by
  obtain ⟨C', hC'⟩ := uniformBT_prime_of_uniformPsiMeanHyp164Ex h
  refine ⟨C', fun X ℓ E hℓ _hℓ3 hX hℓsq hrange => ?_⟩
  have hr : (ℓ.totient : ℝ) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [totient_prime_cast227 hℓ]; exact hrange
  have hbt := hC' X ℓ 1 hℓ hX hℓsq (Nat.coprime_one_left ℓ) hr
  rw [totient_prime_cast227 hℓ] at hbt
  exact (apFinset169_card_le_piAP_prime227 hℓ E).trans hbt

/-- **Range check (Phase 227, Tier A arithmetic):** `ℓ·log X ≤ √X` with
`log X ≥ 1` implies both Phase 164 range hypotheses at `q = ℓ`:
`ℓ² ≤ X` and `(ℓ−1)·log X ≤ √X`. -/
theorem range227_of_mul_log_le {X ℓ : ℕ} (_hℓ3 : 3 ≤ ℓ)
    (hlog1 : 1 ≤ Real.log (X : ℝ))
    (h : (ℓ : ℝ) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ)) :
    (ℓ : ℝ) ^ 2 ≤ (X : ℝ) ∧
      ((ℓ : ℝ) - 1) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) := by
  have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hℓle : (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) := by
    calc (ℓ : ℝ) = (ℓ : ℝ) * 1 := by ring
      _ ≤ (ℓ : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left hlog1 hℓnn
      _ ≤ Real.sqrt (X : ℝ) := h
  have hsq : (ℓ : ℝ) ^ 2 ≤ (X : ℝ) := by
    have h2 := pow_le_pow_left₀ hℓnn hℓle 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg X)] at h2
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have h2 : ((ℓ : ℝ) - 1) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith : (ℓ : ℝ) - 1 ≤ (ℓ : ℝ))
      hlognn).trans h
  exact ⟨hsq, h2⟩

/-- **Conditional BT in the `ℓ·log X ≤ √X` range (Phase 227, Tier B):**
under `∃ C ≥ 0, UniformPsiMeanHyp164 C`, the density bound
`N_ℓ ≤ C'·X/((ℓ−1)·log X)` holds whenever `1 ≤ log X` and
`ℓ·log X ≤ √X` (e.g. for `ℓ ≤ √X/(log X)²` and `X` large). -/
theorem apCard_le_of_uniformPsiMeanHyp164Ex_of_mul_log_le227
    (h : ∃ C : ℝ, 0 ≤ C ∧ UniformPsiMeanHyp164 C) :
    ∃ C' : ℝ, ∀ X ℓ : ℕ, ∀ E : Finset ℕ, ℓ.Prime → 3 ≤ ℓ → 2 ≤ X →
      1 ≤ Real.log (X : ℝ) →
      (ℓ : ℝ) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) →
      ((apFinset169 X ℓ E).card : ℝ)
        ≤ C' * (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) := by
  obtain ⟨C', hC'⟩ := apCard_le_of_uniformPsiMeanHyp164Ex227 h
  refine ⟨C', fun X ℓ E hℓ hℓ3 hX hlog1 hmul => ?_⟩
  obtain ⟨hsq, hrange⟩ := range227_of_mul_log_le hℓ3 hlog1 hmul
  exact hC' X ℓ E hℓ hℓ3 hX hsq hrange

/-! ## 4. The named Selberg input on the full level range (Tier B) -/

/-- **Named missing input (Phase 227): the Selberg upper-bound-sieve
estimate at modulus `2ℓ`, full range.**  `π(X; 2ℓ, 1) ≤ C·X/((ℓ−1)·log X)`
for all prime `3 ≤ ℓ ≤ √X·log X`.  This is exactly the Brun–Titchmarsh /
upper-bound-sieve statement; it is *assumed here, not proved*.  Neither
Phase 135/164 (prime modulus, `√φ·√log` loss, range `q² ≤ X`) nor the
unconditional `SharpWidth173` supplies it (see §5 audit). -/
def SelbergAPUpper227 (C : ℝ) : Prop :=
  ∀ X ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → 2 ≤ X →
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) →
    (piAP X (2 * ℓ) 1 : ℝ) ≤ C * (X : ℝ)
      / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))

/-- **Exact reduction from the Selberg input (Phase 227, Tier B):**
`SelbergAPUpper227 C` gives `N_ℓ ≤ C·X/((ℓ−1)·log X)` on the full
range `ℓ ≤ √X·log X`, by `apFinset169_card_le_piAP_two_mul227`. -/
theorem apCard_le_of_selberg227 {C : ℝ} (h : SelbergAPUpper227 C)
    {X ℓ : ℕ} {E : Finset ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hX : 2 ≤ X)
    (hrange : (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :
    ((apFinset169 X ℓ E).card : ℝ)
      ≤ C * (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) :=
  (apFinset169_card_le_piAP_two_mul227 hℓ E).trans (h X ℓ hℓ hℓ3 hX hrange)

/-- **Selberg input in existential form (Phase 227, Tier B).** -/
theorem apCard_le_of_selbergEx227
    (h : ∃ C : ℝ, 0 ≤ C ∧ SelbergAPUpper227 C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ X ℓ : ℕ, ∀ E : Finset ℕ, ℓ.Prime → 3 ≤ ℓ →
      2 ≤ X → (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) →
      ((apFinset169 X ℓ E).card : ℝ)
        ≤ C' * (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) := by
  obtain ⟨C, hC, hselb⟩ := h
  exact ⟨C, hC, fun X ℓ E hℓ hℓ3 hX hrange =>
    apCard_le_of_selberg227 hselb hℓ hℓ3 hX hrange⟩

/-- **Phase 226 density form from the Selberg input (Phase 227, Tier B):**
under `∃ C ≥ 0, SelbergAPUpper227 C` there is `C' ≥ 0` with
`N_ℓ ≤ C'·X/(ℓ·log X)` on the full range (the conversion
`(ℓ−1)⁻¹ ≤ 2·ℓ⁻¹` for `ℓ ≥ 3` applied to `apCard_le_of_selberg227`). -/
theorem apCard_le_of_selbergEx_div_ell227
    (h : ∃ C : ℝ, 0 ≤ C ∧ SelbergAPUpper227 C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ X ℓ : ℕ, ∀ E : Finset ℕ, ℓ.Prime → 3 ≤ ℓ →
      2 ≤ X → (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) →
      ((apFinset169 X ℓ E).card : ℝ)
        ≤ C' * (X : ℝ) / ((ℓ : ℝ) * Real.log (X : ℝ)) := by
  obtain ⟨C, hC, hselb⟩ := h
  refine ⟨2 * C, by linarith, fun X ℓ E hℓ hℓ3 hX hrange => ?_⟩
  have h1 := apCard_le_of_selberg227 hselb hℓ hℓ3 hX hrange (E := E)
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hXnn : (0 : ℝ) ≤ C * (X : ℝ) := mul_nonneg hC (Nat.cast_nonneg X)
  have hden : (ℓ : ℝ) / 2 * Real.log (X : ℝ)
      ≤ ((ℓ : ℝ) - 1) * Real.log (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hlogpos.le
  have hposden : (0 : ℝ) < (ℓ : ℝ) / 2 * Real.log (X : ℝ) :=
    mul_pos (by linarith) hlogpos
  have hconv : C * (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))
      ≤ (2 * C) * (X : ℝ) / ((ℓ : ℝ) * Real.log (X : ℝ)) := by
    calc C * (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))
        ≤ C * (X : ℝ) / ((ℓ : ℝ) / 2 * Real.log (X : ℝ)) :=
          div_le_div_of_nonneg_left hXnn hposden hden
      _ = (2 * C) * (X : ℝ) / ((ℓ : ℝ) * Real.log (X : ℝ)) := by
          field_simp
  exact h1.trans hconv

/-- **The exact `hdens` input of Phase 226 (Phase 227, Tier B):** under
the named Selberg input there is `C' ≥ 0` such that for every `X` and
every `ℓ ∈ levelRange169 X` (prime `3 ≤ ℓ ≤ √X·log X`) and every
exception finset `E`, `#(apFinset169 X ℓ E) ≤ C'·X/(ℓ·log X)` — precisely
the hypothesis `hdens` of Phase 226's
`sum_harm_offEq_le_of_apDensity226`.  (Recall Phase 226's audit: this
bounds each of `∑ Harm`, `∑ OffEq` separately only at the
`X²/(log X)²` scale; the centered cancellation remains essential.) -/
theorem apDensity_of_selbergEx227
    (h : ∃ C : ℝ, 0 ≤ C ∧ SelbergAPUpper227 C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ X : ℕ, ∀ ℓ ∈ levelRange169 X, ∀ E : Finset ℕ,
      ((apFinset169 X ℓ E).card : ℝ)
        ≤ C' * (X : ℝ) / ((ℓ : ℝ) * Real.log (X : ℝ)) := by
  obtain ⟨C', hC', hbd⟩ := apCard_le_of_selbergEx_div_ell227 h
  refine ⟨C', hC', fun X ℓ hℓmem E => ?_⟩
  obtain ⟨hℓ3, hℓX, hℓp, hℓrange⟩ := mem_levelRange169.mp hℓmem
  exact hbd X ℓ E hℓp hℓ3 (by omega) hℓrange

/-! ## 5. Audit: `SharpWidth173`, the `ψ`-rate wirings, and `π↔ψ` (Tier C) -/

/-- **Unconditional sharp width for `ζ` (Phase 219, restated):**
`∃ c₂ > 0, SharpWidth173 c₂`.  Tier A for `ζ` alone; it is one of four
inputs in the `ψ`-rate wiring below, and says nothing about
`L(s, χ)` for `χ mod 2ℓ`. -/
theorem sharpWidth_exists227 :
    ∃ c2 : ℝ, 0 < c2 ∧ SharpWidth173 c2 :=
  exists_sharpWidth173_unconditional219

/-- **Sharp-width `ψ`-rate wiring (Phase 178, restated):** `psiRate173`
follows from `SharpWidth173 c'` *together with* the three named inputs
`LogDerivBound177 c A B` (strip log-derivative bound, Phase 177 — not
proved unconditionally), `SmallLogDerivHyp178 Cpp Bs` and
`PerronRectHyp178 c'`.  The unconditional `SharpWidth173` of Phase 219
discharges only the second hypothesis here. -/
theorem psiRate_of_sharp227 {c c' A B Cpp Bs : ℝ} (hc : 0 ≤ c) (hcc : c' ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCpp : 0 ≤ Cpp) (hBs : 0 ≤ Bs)
    (hLD : LogDerivBound177 c A B) (hZFR : SharpWidth173 c')
    (hSmall : SmallLogDerivHyp178 Cpp Bs) (hPerron : PerronRectHyp178 c') :
    psiRate173 :=
  psiRate_of_sharp178 hc hcc hA hB hCpp hBs hLD hZFR hSmall hPerron

/-- **Phase 200 `ψ`-rate wiring (restated):** `psiRate173` from
`VerticalLogDerivBound199 Cv`, `SmallStripZeroFree200 c0` and
`HorizontalEdgeBound200 Ch` — all three named, none discharged by
`SharpWidth173` (which is for `ζ` at width `c/log`, whereas the vertical
input is at width `c/(log)²` with a shifted-line integral bound). -/
theorem psiRate_of_named227 {Cv c0 Ch : ℝ} (hc0 : 0 < c0)
    (hV : VerticalLogDerivBound199 Cv) (hSmall : SmallStripZeroFree200 c0)
    (hH : HorizontalEdgeBound200 Ch) :
    psiRate173 :=
  psiRate_of_named200 hc0 hV hSmall hH

/-- **Endpoint AP deviation with primitive term (Phase 219APDevSmall,
restated):** from `psiRate173` (itself conditional, above), uniformly in
prime `ℓ ≥ 3`,
`|ψ(X;2ℓ,1) − X/φ(2ℓ)| ≤ C·X/((ℓ−1)·log²X) + primT219 X ℓ + 3·log X`.
The density bound would need `primT219 X ℓ ≪ X/((ℓ−1)·log²X)` per-`ℓ`
uniformly — not supplied by `BVChi166` (averaged over levels, endpoint
only) nor by the graded form, which needs `EndpointDomination219`. -/
theorem psiAP_two_mul_dev_of_psiRate227 (hpsi : psiRate173) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ∀ X ≥ X₀,
      |psiAP X (2 * ℓ) 1 - (X : ℝ) / ((2 * ℓ).totient : ℝ)| ≤
        C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)
          + primT219 X ℓ + 3 * Real.log (X : ℝ) :=
  psiAP_two_mul_prime_dev219 hpsi

/-- **One-sided `π↔ψ` conversion (Phase 176, restated):** under
`PsiAPDevBound175 X q a E`, `π(X;q,a) ≤ X/(φ(q)·log X) + E/log X +
E/log 2 + 4X/(log X)² + 11√X`.  The conversion is complete in-tree; the
missing input for a density bound is the deviation bound `E` at the
`(log X)⁻²` scale uniformly in the modulus. -/
theorem piAP_le_of_psiDev227 {X q a : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) {E : ℝ}
    (hE : PsiAPDevBound175 X q a E) :
    (piAP X q a : ℝ) ≤ (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
      + (E / Real.log (X : ℝ) + E / Real.log 2
        + 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 11 * Real.sqrt (X : ℝ)) := by
  have h := piAP_sub_main_le176 hX hq hE
  have hle := le_abs_self ((piAP X q a : ℝ)
    - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)))
  linarith

/-- **Density bound from a graded `ψ`-deviation (Phase 227, Tier A as an
implication):** under `PsiAPDevBound175 X (2ℓ) 1 E` (prime `ℓ ≥ 3`),
`N_ℓ ≤ X/((ℓ−1)·log X) + E/log X + E/log 2 + 4X/(log X)² + 11√X`.
If `E` were `O(X/((ℓ−1)·log²X))` uniformly in `ℓ`, this would give the
target density bound up to the `11√X` term (absorbed when
`(ℓ−1)·log X ≤ √X`); such an `E` is exactly the open graded AP-deviation
input audited above. -/
theorem apCard_le_of_psiDev227 {X ℓ : ℕ} {F : Finset ℕ} {E : ℝ}
    (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hX : 2 ≤ X)
    (hE : PsiAPDevBound175 X (2 * ℓ) 1 E) :
    ((apFinset169 X ℓ F).card : ℝ)
      ≤ (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))
        + (E / Real.log (X : ℝ) + E / Real.log 2
          + 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 11 * Real.sqrt (X : ℝ)) := by
  have hφ : ((2 * ℓ).totient : ℝ) = (ℓ : ℝ) - 1 := by
    rw [totient_two_mul_prime172 hℓ hℓ3, Nat.cast_sub hℓ.one_le]
    norm_num
  have hpi := piAP_le_of_psiDev227 (X := X) (q := 2 * ℓ) (a := 1) hX
    (by omega) hE
  rw [hφ] at hpi
  exact (apFinset169_card_le_piAP_two_mul227 hℓ F).trans hpi

end ProofGen.Erdos479
