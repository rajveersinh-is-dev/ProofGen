module

public import ProofGen.Erdos479.Phase183APDevSmall
public import ProofGen.Erdos479.Phase166BV
public import ProofGen.Erdos479.Phase174ConductorGroup

/-!
# Erdős Problem 479: Phase 219 — resolving the APDevSmall contradiction (idea I3)

Execution of round-1 idea I3 (`research/breakthrough/IDEA_D_meta.md`, I3;
also `IDEA_A_analytic` idea 5): the Phase 183 docstring records that
`BVLevelSum183`'s reduction to `BVChi166` needs exactly the (then
unformalized) fact that levels `2` and `2ℓ` (`ℓ` odd prime) carry no
primitive characters.

## What is proved here

1. **Primitive emptiness (Tier C, unconditional).**
   `card_primitive_one219`: exactly one primitive character mod `1`.
   `card_primitive_prime219`: `#prim(p) = p − 2` for prime `p`.
   `empty_primitive_two219`: no primitive character mod `2`.
   `divisors_two_mul_prime219`: `(2ℓ).divisors = {1, 2, ℓ, 2ℓ}`.
   `empty_primitive_two_mul_prime219`: no primitive character mod `2ℓ`
   for odd prime `ℓ ≥ 3`. All from `sum_card_primitive_eq_totient174`
   (Phase 174) by counting; the predicates are Phase 174's
   `Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)`.

2. **Grouped `ψ`-form at `2ℓ` (Tier B).**
   `psiAP_two_mul_prime_eq_prim219`: the Phase 174 grouped form at
   `q = 2ℓ` collapses (by 1) to the conductor-`1` term and the
   conductor-`ℓ` primitive terms only:
   `ψ(X;2ℓ,1) = φ(2ℓ)⁻¹[(ψ(X) − corr₁) + Σ_{ψ prim ℓ}(ψ(X,ψ) − corr_ψ)]`.

3. **BV level sum from `BVChi166` (Tier B).** With the primitive character
   term `primT219 X ℓ = (Σ_{ψ prim mod ℓ} ‖ψ(X,ψ)‖)/(ℓ−1)`,
   `BVLevelSum183_of_BVChi166`: `BVChi166 2 C` (with `0 ≤ C`) implies
   `BVLevelSum183 C primT219`, with the *same* constant `C` and exponent
   `A = 2` (`Q = levelCut172 X ≤ √X/(log X)³`). At each prime level
   `ℓ ∈ apLevels183 X` the term is `ℓ⁻¹·(Σ_{prim ℓ}‖ψ‖/φ(ℓ)) ≤
   Σ_{prim ℓ}‖ψ‖/φ(ℓ)`, and `ℓ ≤ levelCut172 X`, so the sum is dominated
   by `primAbsSum166 (levelCut172 X) X`.

4. **Endpoint deviation with primitive term (Tier B).**
   `psiAP_two_mul_prime_dev219`: from `psiRate173` (named, Phase 173),
   uniformly in prime `ℓ ≥ 3`,
   `|ψ(X;2ℓ,1) − X/φ(2ℓ)| ≤ Cψ·X/((ℓ−1)log²X) + primT219 X ℓ + 3 log X`.
   The `3 log X` is exact: there are `1 + (ℓ−2) = ℓ−1 = φ(2ℓ)` correction
   terms (conductor `1` plus conductor `ℓ`), each `≤ 3 log X`
   (`correction_norm_le174`, `ω(2ℓ) ≤ 3`), divided by `φ(2ℓ)`.

5. **Step 3 (graded deviation) — conditional, with the exact blocker.**
   `thetaAP_mono219` (θ is monotone), `abs_psiAP_sub_div_le_trivial219`
   (`|ψ(n;q,a) − n/φ| ≤ 13n`), `div_log_sq_mono219`
   (`n/log²n` monotone for `n ≥ 16`), and
   `graded_of_endpoint219_of_domination219`: **if** in addition the
   primitive term is dominated in the argument,
   `D219 T := ∀ X ℓ n, n ≤ X → T n ℓ ≤ T X ℓ`, applied to `primT219`,
   **then** the endpoint bound at every `n ≤ X` assembles into a graded
   `PsiAPDevBound175` bound (with an additive `13·N₁` constant absorbing
   `n < N₁`, `N₁` the endpoint threshold). 

   `D219 primT219` is **not** proved and does not follow from `BVChi166` +
   `psiRate173`: those control `primT219 t ℓ` at each fixed argument `t`
   (averaged over `ℓ`), not its monotonicity in `t`. `primT219 t ℓ` is a
   sum of norms of partial character sums `ψ(t,χ)`; partial sums are not
   monotone in `t` (cancellation at the endpoint `X` does not bound
   intermediate values). θ-monotonicity alone gives only the upper bound
   `θ(n) ≤ θ(X)`; a lower bound `θ(n) ≥ θ(X) − (θ(X)−θ(n))` needs control
   of the increment, which is the same graded problem. The Abel identity
   in `piAP_sub_main_le_phi176` (Phase 183) integrates
   `(θ(t) − t/φ)/(t log²t)` over *every* `t ∈ [2,X]`, so removing
   `GradedPsiAPDevHyp183` requires an *integral* form of the BV bound
   (`∫ primT219 t ℓ /(t log²t) dt` summed over `ℓ`), not the endpoint
   `BVLevelSum183`. That integral swap is not in the tree; hence Tier A
   (`APDevSmallHyp172` from `psiRate173` + `BVChi166` with no graded
   hypothesis) is **not** claimed. Tier achieved: **B** (steps 1+2).

Erdős 479 remains open. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped ArithmeticFunction Topology

/-! ## 1. Primitive character counts (Phase 219) -/

/-- **Primitive characters mod `1` (Phase 219):** the filter is `{1}`.
`DirichletCharacter.level_one` gives uniqueness mod `1` and
`DirichletCharacter.isPrimitive_one_level_one` gives primitivity of `1`. -/
theorem filter_primitive_one219 :
    Finset.univ.filter (fun ψ : DirichletCharacter ℂ 1 => ψ.IsPrimitive) = {1} := by
  ext ψ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro _
    exact DirichletCharacter.level_one ψ
  · intro h
    rw [h]
    exact DirichletCharacter.isPrimitive_one_level_one

/-- **Count of primitive characters mod `1` (Phase 219):** `1`. -/
theorem card_primitive_one219 :
    (Finset.univ.filter (fun ψ : DirichletCharacter ℂ 1 => ψ.IsPrimitive)).card = 1 := by
  rw [filter_primitive_one219, Finset.card_singleton]

/-- **Count of primitive characters at a prime (Phase 219):**
`#{ψ prim. mod p} = p − 2` for prime `p`, from
`sum_card_primitive_eq_totient174` at `q = p` (`p.divisors = {1,p}`,
`φ(p) = p−1`, `#prim(1) = 1`). -/
theorem card_primitive_prime219 {p : ℕ} (hp : p.Prime) :
    (Finset.univ.filter (fun ψ : DirichletCharacter ℂ p => ψ.IsPrimitive)).card = p - 2 := by
  have : NeZero p := ⟨by have := hp.two_le; omega⟩
  have h := sum_card_primitive_eq_totient174 (q := p)
  rw [hp.divisors, Nat.totient_prime hp] at h
  have h1p : (1 : ℕ) ∉ ({p} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    exact fun he => hp.ne_one he.symm
  rw [Finset.sum_insert h1p, Finset.sum_singleton, card_primitive_one219] at h
  omega

/-- **No primitive characters mod `2` (Phase 219):** the special case
`p = 2` of `card_primitive_prime219` (`2 − 2 = 0`). -/
theorem empty_primitive_two219 :
    Finset.univ.filter (fun ψ : DirichletCharacter ℂ 2 => ψ.IsPrimitive) = ∅ := by
  have h := card_primitive_prime219 Nat.prime_two
  simp only [show (2 : ℕ) - 2 = 0 from rfl] at h
  exact Finset.card_eq_zero.mp h

/-- **Card form of `empty_primitive_two219`.** -/
theorem card_primitive_two219 :
    (Finset.univ.filter (fun ψ : DirichletCharacter ℂ 2 => ψ.IsPrimitive)).card = 0 := by
  have h := card_primitive_prime219 Nat.prime_two
  simpa using h

/-- **Divisors of `2ℓ` (Phase 219):** for prime `ℓ ≥ 3`,
`(2ℓ).divisors = {1, 2, ℓ, 2ℓ}`. If `ℓ ∤ d` and `d ∣ 2ℓ` then
`d ∣ 2` by coprimality with `ℓ`; if `ℓ ∣ d`, write `d = ℓe` with
`e ∣ 2`. -/
theorem divisors_two_mul_prime219 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    (2 * ℓ).divisors = {1, 2, ℓ, 2 * ℓ} := by
  have hℓ0 : 0 < ℓ := by omega
  ext d
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨hd, -⟩
    by_cases hℓd : ℓ ∣ d
    · obtain ⟨e, rfl⟩ := hℓd
      have he2 : e ∣ 2 := by
        have h : ℓ * e ∣ ℓ * 2 := by
          have := hd
          rwa [mul_comm (2 : ℕ) ℓ] at this
        exact (Nat.mul_dvd_mul_iff_left hℓ0).mp h
      rw [Nat.dvd_prime Nat.prime_two] at he2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases he2 with rfl | rfl
      · simp
      · right; right; right; ring
    · have hcop : Nat.Coprime d ℓ :=
        ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓd).symm
      have hd2 : d ∣ 2 := hcop.dvd_of_dvd_mul_right hd
      rw [Nat.dvd_prime Nat.prime_two] at hd2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hd2 with rfl | rfl
      · left; rfl
      · right; left; rfl
  · intro hdmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdmem
    refine ⟨?_, by have := hℓ.two_le; omega⟩
    rcases hdmem with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨ℓ, by ring⟩
    · exact ⟨2, by ring⟩
    · exact dvd_rfl

/-- **Expansion of a sum over `(2ℓ).divisors` (Phase 219).** -/
theorem sum_divisors_two_mul_prime219 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    (∑ d ∈ (2 * ℓ).divisors, F d) = F 1 + F 2 + F ℓ + F (2 * ℓ) := by
  rw [divisors_two_mul_prime219 hℓ hℓ3]
  have h1 : (1 : ℕ) ∉ ({2, ℓ, 2 * ℓ} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h2 : (2 : ℕ) ∉ ({ℓ, 2 * ℓ} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h3 : ℓ ∉ ({2 * ℓ} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]
  rw [add_assoc, add_assoc]

/-- **No primitive characters mod `2ℓ` (Phase 219):** for odd prime
`ℓ ≥ 3`, `#prim(2ℓ) = 0`. From `sum_card_primitive_eq_totient174` at
`q = 2ℓ`: the divisor sum is `1 + 0 + (ℓ−2) + #prim(2ℓ) = φ(2ℓ) = ℓ−1`. -/
theorem empty_primitive_two_mul_prime219 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    Finset.univ.filter (fun ψ : DirichletCharacter ℂ (2 * ℓ) => ψ.IsPrimitive) = ∅ := by
  have : NeZero (2 * ℓ) := ⟨by have := hℓ.two_le; omega⟩
  have h := sum_card_primitive_eq_totient174 (q := 2 * ℓ)
  rw [sum_divisors_two_mul_prime219 hℓ hℓ3] at h
  rw [totient_two_mul_prime172 hℓ hℓ3, card_primitive_one219, card_primitive_two219,
    card_primitive_prime219 hℓ] at h
  have hcard : (Finset.univ.filter
      (fun ψ : DirichletCharacter ℂ (2 * ℓ) => ψ.IsPrimitive)).card = 0 := by omega
  exact Finset.card_eq_zero.mp hcard

/-- **Card form of `empty_primitive_two_mul_prime219`.** -/
theorem card_primitive_two_mul_prime219 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    (Finset.univ.filter (fun ψ : DirichletCharacter ℂ (2 * ℓ) => ψ.IsPrimitive)).card = 0 := by
  have : NeZero (2 * ℓ) := ⟨by have := hℓ.two_le; omega⟩
  have h := sum_card_primitive_eq_totient174 (q := 2 * ℓ)
  rw [sum_divisors_two_mul_prime219 hℓ hℓ3, totient_two_mul_prime172 hℓ hℓ3,
    card_primitive_one219, card_primitive_two219, card_primitive_prime219 hℓ] at h
  omega

/-! ## 2. Primitive character term and the BV level sum (Phase 219) -/

/-- **Primitive character sum at prime level `ℓ` (Phase 219):**
`Σ_{ψ prim. mod ℓ} ‖ψ(X,ψ)‖`, the numerator of `primT219`. -/
noncomputable def primCharSum219 (X ℓ : ℕ) : ℝ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
    ‖psiChi X ψ‖

theorem primCharSum219_nonneg (X ℓ : ℕ) : 0 ≤ primCharSum219 X ℓ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **Primitive character term `T` for `BVLevelSum183`/`GradedPsiAPDevHyp183`
(Phase 219):** `T X ℓ = (Σ_{ψ prim. mod ℓ} ‖ψ(X,ψ)‖)/(ℓ−1)`, with
`ℓ−1 = φ(ℓ)` at prime `ℓ`. -/
noncomputable def primT219 (X ℓ : ℕ) : ℝ :=
  primCharSum219 X ℓ / ((ℓ : ℝ) - 1)

theorem primT219_nonneg_of_three_le {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (X : ℕ) :
    0 ≤ primT219 X ℓ := by
  have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    linarith
  unfold primT219
  exact div_nonneg (primCharSum219_nonneg X ℓ) h1.le

/-- **Per-level comparison with `primAbsSum166` (Phase 219):** for prime
`ℓ ≥ 3`, `ℓ⁻¹ · primT219 X ℓ ≤ Σ_{ψ prim. mod ℓ} ‖ψ(X,ψ)‖/φ(ℓ)`, since
`φ(ℓ) = ℓ−1` and `ℓ⁻¹ ≤ 1`. -/
theorem inv_mul_primT219_le219 {X ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    (ℓ : ℝ)⁻¹ * primT219 X ℓ ≤
      ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
        ‖psiChi X ψ‖ / (ℓ.totient : ℝ) := by
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hφ : (ℓ.totient : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.totient_prime hℓ, Nat.cast_sub hℓ.one_le]
    norm_num
  have hinv : (ℓ : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by linarith : (0 : ℝ) < (ℓ : ℝ))]
    linarith
  have hSnn : 0 ≤ ∑ ψ ∈ Finset.univ.filter
      (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
      ‖psiChi X ψ‖ / ((ℓ : ℝ) - 1) :=
    Finset.sum_nonneg fun ψ _ => div_nonneg (norm_nonneg _) (by linarith)
  calc (ℓ : ℝ)⁻¹ * primT219 X ℓ
      = (ℓ : ℝ)⁻¹ * (∑ ψ ∈ Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChi X ψ‖ / ((ℓ : ℝ) - 1)) := by
        rw [primT219, primCharSum219, Finset.sum_div]
    _ ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChi X ψ‖ / ((ℓ : ℝ) - 1) :=
        mul_le_of_le_one_left hSnn hinv
    _ = ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChi X ψ‖ / (ℓ.totient : ℝ) := by rw [hφ]

/-- **`BVLevelSum183` from `BVChi166` (Phase 219, Tier B):** `BVChi166 2 C`
with `0 ≤ C` implies `BVLevelSum183 C primT219`, with the same constant.
At `A = 2` the BV range is `Q ≤ √X/(log X)³`, exactly `levelCut172 X`;
each ap-level term is dominated by the corresponding `primAbsSum166`
inner sum (`inv_mul_primT219_le219`). For `X` with
`¬(1 ≤ levelCut172 X ∧ 2 ≤ X)` the ap-level finset is empty. -/
theorem BVLevelSum183_of_BVChi166 {C : ℝ} (hC : 0 ≤ C) (hBV : BVChi166 2 C) :
    BVLevelSum183 C primT219 := by
  intro X
  have hRHSnn : 0 ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    div_nonneg (mul_nonneg hC (Nat.cast_nonneg X)) (by positivity)
  by_cases hcond : 1 ≤ levelCut172 X ∧ 2 ≤ X
  · obtain ⟨hcut, hX⟩ := hcond
    have hrange : (levelCut172 X : ℝ) ≤
        Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (2 + 1) := by
      have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
      have hnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
        div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hlognn 3)
      have hfloor : ((levelCut172 X : ℕ) : ℝ) ≤
          Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
        Nat.floor_le hnn
      have h23 : (2 + 1 : ℕ) = 3 := rfl
      rw [h23]
      exact hfloor
    have hBVX : primAbsSum166 (levelCut172 X) X ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
      hBV X (levelCut172 X) hcut hX hrange
    have hper : ∀ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ ≤
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChi X ψ‖ / (ℓ.totient : ℝ) := by
      intro ℓ hℓ
      exact inv_mul_primT219_le219 (prime_of_mem_apLevels183 hℓ)
        (three_le_of_mem_apLevels183 hℓ)
    have hsub : apLevels183 X ⊆ Finset.Icc 2 (levelCut172 X) := by
      intro ℓ hℓ
      obtain ⟨h3, -, -, -, hcutℓ⟩ := mem_apLevels183.mp hℓ
      exact Finset.mem_Icc.mpr ⟨by omega, hcutℓ⟩
    have hle : (∑ ℓ ∈ apLevels183 X,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
            ‖psiChi X ψ‖ / (ℓ.totient : ℝ))
        ≤ primAbsSum166 (levelCut172 X) X := by
      unfold primAbsSum166
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun q _ _ => Finset.sum_nonneg fun ψ _ =>
          div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    exact ((Finset.sum_le_sum hper).trans hle).trans hBVX
  · -- apLevels183 X is empty
    have hempty : apLevels183 X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      obtain ⟨h3, hℓX, -, -, hcutℓ⟩ := mem_apLevels183.mp hℓ
      exact hcond ⟨by omega, by omega⟩
    rw [hempty, Finset.sum_empty]
    exact hRHSnn

/-! ## 3. Grouped form at `2ℓ` and endpoint deviation (Phase 219) -/

/-- **Grouped form at `2ℓ` with only conductors `1` and `ℓ` (Phase 219):**
expanding Phase 174's grouped form over `(2ℓ).divisors = {1,2,ℓ,2ℓ}`
and using `empty_primitive_two219`/`empty_primitive_two_mul_prime219`,
`ψ(X;2ℓ,1) = φ(2ℓ)⁻¹[(ψ(X)−corr₁) + Σ_{ψ prim ℓ}(ψ(X,ψ)−corr_ψ)]`. -/
theorem psiAP_two_mul_prime_eq_prim219 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (X : ℕ) :
    ((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) =
      ((2 * ℓ).totient : ℂ)⁻¹ *
        ((((psiNat173 X : ℝ) : ℂ) - correction174 (2 * ℓ) (1 : DirichletCharacter ℂ 1) X)
          + ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
              (psiChi X ψ - correction174 (2 * ℓ) ψ X)) := by
  have : NeZero (2 * ℓ) := ⟨by have := hℓ.two_le; omega⟩
  rw [psiAP_two_mul_prime_eq_grouped174 hℓ X]
  congr 1
  rw [sum_divisors_two_mul_prime219 hℓ hℓ3
    (fun d => ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
      (psiChi X ψ - correction174 (2 * ℓ) ψ X)),
    empty_primitive_two219, empty_primitive_two_mul_prime219 hℓ hℓ3,
    filter_primitive_one219]
  simp only [Finset.sum_empty, Finset.sum_singleton]
  rw [← psiChi_one_mod_one173]
  abel

/-- **Correction bound at `2ℓ` (Phase 219):** `‖corr_{2ℓ} ψ X‖ ≤ 3 log X`
for any character ψ, from `correction_norm_le174` and `ω(2ℓ) ≤ 3`. -/
theorem correction_two_mul_norm_le219 {ℓ d : ℕ} (hℓ : ℓ.Prime)
    (ψ : DirichletCharacter ℂ d) (X : ℕ) :
    ‖correction174 (2 * ℓ) ψ X‖ ≤ 3 * Real.log (X : ℝ) := by
  have : NeZero (2 * ℓ) := ⟨by have := hℓ.two_le; omega⟩
  have h := correction_norm_le174 (q := 2 * ℓ) ψ X
  have hω : ((2 * ℓ).primeFactors.card : ℝ) ≤ 3 := by
    exact_mod_cast primeFactors_two_mul_prime_card_le174 hℓ
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    simpa using h
  · have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hX)
    exact h.trans (mul_le_mul_of_nonneg_right hω hlognn)

/-- **Endpoint ψ-deviation at `2ℓ` with the primitive term (Phase 219,
uniform in `ℓ`):** from `psiRate173` (named input), for prime `ℓ ≥ 3`,
`|ψ(X;2ℓ,1) − X/φ(2ℓ)| ≤ Cψ·X/((ℓ−1)log²X) + primT219 X ℓ + 3 log X`.
The correction terms are `1 + (ℓ−2) = ℓ−1 = φ(2ℓ)` in number, each
`≤ 3 log X`, contributing exactly `3 log X` after division by `φ(2ℓ)`. -/
theorem psiAP_two_mul_prime_dev219 (hpsi : psiRate173) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ∀ X ≥ X₀,
      |psiAP X (2 * ℓ) 1 - (X : ℝ) / ((2 * ℓ).totient : ℝ)| ≤
        C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)
          + primT219 X ℓ + 3 * Real.log (X : ℝ) := by
  obtain ⟨Cψ, hCψ, X₀ψ, hX₀ψ⟩ := hpsi
  refine ⟨Cψ, hCψ, max X₀ψ 2, fun ℓ hℓ hℓ3 X hX => ?_⟩
  have hXX₀ : X₀ψ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  have : NeZero (2 * ℓ) := ⟨by have := hℓ.two_le; omega⟩
  have hψ := hX₀ψ X hXX₀
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogXnn : (0 : ℝ) ≤ Real.log (X : ℝ) := hlogXpos.le
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hφpos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hφR : ((2 * ℓ).totient : ℝ) = (ℓ : ℝ) - 1 := by
    rw [totient_two_mul_prime172 hℓ hℓ3, Nat.cast_sub hℓ.one_le]
    norm_num
  have hcorr1 := correction_two_mul_norm_le219 hℓ (1 : DirichletCharacter ℂ 1) X
  -- the grouped sum, split principal / primitive-ℓ
  have hgrouped := psiAP_two_mul_prime_eq_prim219 hℓ hℓ3 X
  have hdevC : ((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) - (X : ℂ) / ((2 * ℓ).totient : ℂ)
      = ((2 * ℓ).totient : ℂ)⁻¹ *
          ((((psiNat173 X : ℝ) : ℂ) - (X : ℂ)
              - correction174 (2 * ℓ) (1 : DirichletCharacter ℂ 1) X)
            + ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
                (psiChi X ψ - correction174 (2 * ℓ) ψ X)) := by
    rw [hgrouped]
    ring
  have hnorm1 : ‖((psiNat173 X : ℝ) : ℂ) - (X : ℂ)
      - correction174 (2 * ℓ) (1 : DirichletCharacter ℂ 1) X‖
      ≤ |psiNat173 X - (X : ℝ)| + 3 * Real.log (X : ℝ) := by
    have hcast : ‖((psiNat173 X : ℝ) : ℂ) - (X : ℂ)‖ = |psiNat173 X - (X : ℝ)| := by
      have h : ((psiNat173 X : ℝ) : ℂ) - (X : ℂ)
          = ((psiNat173 X - (X : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h, Complex.norm_real, Real.norm_eq_abs]
    calc ‖((psiNat173 X : ℝ) : ℂ) - (X : ℂ)
            - correction174 (2 * ℓ) (1 : DirichletCharacter ℂ 1) X‖
        ≤ ‖((psiNat173 X : ℝ) : ℂ) - (X : ℂ)‖
            + ‖correction174 (2 * ℓ) (1 : DirichletCharacter ℂ 1) X‖ :=
          norm_sub_le _ _
      _ ≤ |psiNat173 X - (X : ℝ)| + 3 * Real.log (X : ℝ) := by
          rw [hcast]
          exact add_le_add le_rfl hcorr1
  have hnormS : ‖∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
        (psiChi X ψ - correction174 (2 * ℓ) ψ X)‖
      ≤ primCharSum219 X ℓ + ((ℓ : ℝ) - 2) * (3 * Real.log (X : ℝ)) := by
    have hcardℓ : ((Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ)
        = (ℓ : ℝ) - 2 := by
      rw [card_primitive_prime219 hℓ, Nat.cast_sub (by omega : 2 ≤ ℓ)]
      norm_num
    calc ‖∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          (psiChi X ψ - correction174 (2 * ℓ) ψ X)‖
        ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
            ‖psiChi X ψ - correction174 (2 * ℓ) ψ X‖ := norm_sum_le _ _
      _ ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
            (‖psiChi X ψ‖ + ‖correction174 (2 * ℓ) ψ X‖) :=
          Finset.sum_le_sum fun ψ _ => norm_sub_le _ _
      _ = primCharSum219 X ℓ + ∑ ψ ∈ Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
            ‖correction174 (2 * ℓ) ψ X‖ := Finset.sum_add_distrib
      _ ≤ primCharSum219 X ℓ + ∑ _ψ ∈ Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
            (3 * Real.log (X : ℝ)) :=
          add_le_add le_rfl (Finset.sum_le_sum fun ψ _ =>
            correction_two_mul_norm_le219 hℓ ψ X)
      _ = primCharSum219 X ℓ + ((ℓ : ℝ) - 2) * (3 * Real.log (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardℓ]
  have hinner : ‖((((psiNat173 X : ℝ) : ℂ) - (X : ℂ)
        - correction174 (2 * ℓ) (1 : DirichletCharacter ℂ 1) X)
      + ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          (psiChi X ψ - correction174 (2 * ℓ) ψ X))‖
      ≤ |psiNat173 X - (X : ℝ)| + primCharSum219 X ℓ
          + ((ℓ : ℝ) - 1) * (3 * Real.log (X : ℝ)) := by
    have htri := (norm_add_le
      ((((psiNat173 X : ℝ) : ℂ) - (X : ℂ)
        - correction174 (2 * ℓ) (1 : DirichletCharacter ℂ 1) X))
      (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          (psiChi X ψ - correction174 (2 * ℓ) ψ X))).trans
      (add_le_add hnorm1 hnormS)
    have heq : (3 * Real.log (X : ℝ))
        + ((ℓ : ℝ) - 2) * (3 * Real.log (X : ℝ))
        = ((ℓ : ℝ) - 1) * (3 * Real.log (X : ℝ)) := by ring
    linarith [htri, heq]
  have hreal : |psiAP X (2 * ℓ) 1 - (X : ℝ) / ((2 * ℓ).totient : ℝ)|
      = ‖((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) - (X : ℂ) / ((2 * ℓ).totient : ℂ)‖ := by
    have hcast : ((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) - (X : ℂ) / ((2 * ℓ).totient : ℂ)
        = ((psiAP X (2 * ℓ) 1 - (X : ℝ) / ((2 * ℓ).totient : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal, hdevC, norm_mul, norm_inv, Complex.norm_natCast, hφR]
  have hinvnn : (0 : ℝ) ≤ ((ℓ : ℝ) - 1)⁻¹ := by positivity
  have hstep : ((ℓ : ℝ) - 1)⁻¹ * ‖((((psiNat173 X : ℝ) : ℂ) - (X : ℂ)
        - correction174 (2 * ℓ) (1 : DirichletCharacter ℂ 1) X)
      + ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          (psiChi X ψ - correction174 (2 * ℓ) ψ X))‖
      ≤ ((ℓ : ℝ) - 1)⁻¹ * (|psiNat173 X - (X : ℝ)| + primCharSum219 X ℓ
          + ((ℓ : ℝ) - 1) * (3 * Real.log (X : ℝ))) :=
    mul_le_mul_of_nonneg_left hinner hinvnn
  refine hstep.trans ?_
  have hterm1 : ((ℓ : ℝ) - 1)⁻¹ * |psiNat173 X - (X : ℝ)|
      ≤ Cψ * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) := by
    have hle := mul_le_mul_of_nonneg_left hψ hinvnn
    refine hle.trans_eq ?_
    have h1 : ((ℓ : ℝ) - 1) ≠ 0 := ne_of_gt hφpos
    have h2 : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogXpos
    field_simp
  have hterm2 : ((ℓ : ℝ) - 1)⁻¹ * primCharSum219 X ℓ = primT219 X ℓ := by
    rw [primT219]
    ring
  have hterm3 : ((ℓ : ℝ) - 1)⁻¹ * (((ℓ : ℝ) - 1) * (3 * Real.log (X : ℝ)))
      = 3 * Real.log (X : ℝ) := by
    field_simp
  have hdist : ((ℓ : ℝ) - 1)⁻¹ * (|psiNat173 X - (X : ℝ)| + primCharSum219 X ℓ
        + ((ℓ : ℝ) - 1) * (3 * Real.log (X : ℝ)))
      = ((ℓ : ℝ) - 1)⁻¹ * |psiNat173 X - (X : ℝ)|
        + ((ℓ : ℝ) - 1)⁻¹ * primCharSum219 X ℓ
        + ((ℓ : ℝ) - 1)⁻¹ * (((ℓ : ℝ) - 1) * (3 * Real.log (X : ℝ))) := by ring
  rw [hdist, hterm2, hterm3]
  linarith [hterm1]

/-! ## 4. Step 3: θ-monotonicity, trivial deviation, and the graded blocker -/

/-- **θ is monotone (Phase 219):** `thetaAP` is a sub-sum with nonneg terms,
so `n ≤ X → θ(n;q,a) ≤ θ(X;q,a)`. This gives only an *upper* bound for
`θ(n)`; the lower bound needed for a deviation at `n` is the graded
problem itself (see header). -/
theorem thetaAP_mono219 (q a : ℕ) : Monotone (fun X => thetaAP X q a) := by
  intro m n hmn
  unfold thetaAP
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    obtain ⟨hxI, hxP⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hxI).1, (Finset.mem_Icc.mp hxI).2.trans hmn⟩,
        hxP⟩
  · intro x hx _
    exact Real.log_nonneg (by
      exact_mod_cast (Finset.mem_filter.mp hx).2.1.one_le)

/-- **θ-deviation from ψ-deviation (Phase 219):** since
`ψ = θ + ppCorr` with `0 ≤ ppCorr ≤ √n log n` (Phase 175),
`|θ(n;q,a) − n/φ| ≤ |ψ(n;q,a) − n/φ| + √n log n` at each fixed `n`. -/
theorem thetaAP_dev_le_of_psiAP_dev219 {n q a : ℕ} {E : ℝ}
    (hE : |psiAP n q a - (n : ℝ) / (q.totient : ℝ)| ≤ E) :
    |thetaAP n q a - (n : ℝ) / (q.totient : ℝ)|
      ≤ E + Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have heq := psiAP_eq_thetaAP_add_ppCorr175 n q a
  have hppnn := ppCorr175_nonneg n q a
  have hpple := ppCorr175_le_sqrt_mul_log n q a
  have hdiff : thetaAP n q a - (n : ℝ) / (q.totient : ℝ)
      = (psiAP n q a - (n : ℝ) / (q.totient : ℝ)) - ppCorr175 n q a := by
    linarith [heq]
  rw [hdiff]
  have htri : |(psiAP n q a - (n : ℝ) / (q.totient : ℝ)) - ppCorr175 n q a|
      ≤ |psiAP n q a - (n : ℝ) / (q.totient : ℝ)| + ppCorr175 n q a := by
    have h := abs_add_le (psiAP n q a - (n : ℝ) / (q.totient : ℝ))
      (-(ppCorr175 n q a))
    rwa [abs_neg, abs_of_nonneg hppnn, sub_eq_add_neg] at h
  linarith [htri, hE, hpple]

/-- **Trivial ψ bound (Phase 219):** `ψ(X;q,a) ≤ 12X` (sub-sum of
`ψ(X) ≤ 12X`, `sum_vonMangoldt_Icc_le`, Phase 135). -/
theorem psiAP_le219 (X q a : ℕ) : psiAP X q a ≤ 12 * (X : ℝ) := by
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    simp [psiAP]
  · calc psiAP X q a ≤ ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := by
          unfold psiAP
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ 12 * (X : ℝ) := sum_vonMangoldt_Icc_le X hX

/-- **Trivial deviation for all `n` (Phase 219):**
`|ψ(n;q,a) − n/φ(q)| ≤ 13n` for `q ≥ 1`. This is the `t ≤ t₀` piece of
the Abel split in idea I3(3): it is `O(n)`, hence `O(t₀)` for `n ≤ t₀`,
but it is *not* `O(X/log²X)` uniformly for `n` up to `X`. -/
theorem abs_psiAP_sub_div_le_trivial219 {q : ℕ} (hq : 1 ≤ q) (a n : ℕ) :
    |psiAP n q a - (n : ℝ) / (q.totient : ℝ)| ≤ 13 * (n : ℝ) := by
  have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hpsin : 0 ≤ psiAP n q a := by
    unfold psiAP
    exact Finset.sum_nonneg fun m _ => ArithmeticFunction.vonMangoldt_nonneg
  have hmainnn : 0 ≤ (n : ℝ) / (q.totient : ℝ) :=
    div_nonneg (Nat.cast_nonneg n) (by linarith)
  have hmainle : (n : ℝ) / (q.totient : ℝ) ≤ (n : ℝ) :=
    div_le_self (Nat.cast_nonneg n) hφ1
  have hpsile := psiAP_le219 n q a
  rw [abs_le]
  constructor <;> linarith

/-- **`n/log²n` is monotone for `n ≥ 16` (Phase 219):**
`n/(log n)² ≤ X/(log X)²` for `16 ≤ n ≤ X`. Proof: with
`s = √(X/n) ≥ 1`, `log(X/n) = 2 log s ≤ 2(s−1) ≤ (log n)(s−1)` since
`log n ≥ 2`, so `log X ≤ s·log n`; square. -/
theorem div_log_sq_mono219 {n X : ℕ} (hn : 16 ≤ n) (hnX : n ≤ X) :
    (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnXr : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
  have hnposR : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have he : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [he, Real.log_pow]
      norm_num
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hnR
    have h2 := log_two_ge_half175
    linarith [hle, hlog16 ▸ hle]
  have hlognpos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hlogXge : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hnposR hnXr
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  set s : ℝ := Real.sqrt ((X : ℝ) / (n : ℝ)) with hsdef
  have hsnn : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (X : ℝ) / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg n))
  have hs1 : (1 : ℝ) ≤ s := by
    rw [hsdef, Real.one_le_sqrt]
    rw [le_div_iff₀ hnposR]
    linarith [hnXr]
  have hlogratio : Real.log ((X : ℝ) / (n : ℝ)) ≤ Real.log (n : ℝ) * (s - 1) := by
    have heq : Real.log ((X : ℝ) / (n : ℝ)) = 2 * Real.log s := by
      rw [hsdef, Real.log_sqrt (div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg n))]
      ring
    have hlogle : Real.log s ≤ s - 1 :=
      Real.log_le_sub_one_of_pos (by linarith [hs1])
    have hmul : 2 * (s - 1) ≤ Real.log (n : ℝ) * (s - 1) :=
      mul_le_mul_of_nonneg_right hlogn2 (by linarith [hs1])
    linarith [heq, hmul, hlogle]
  have hlogXeq : Real.log (X : ℝ)
      = Real.log (n : ℝ) + Real.log ((X : ℝ) / (n : ℝ)) := by
    have he : (X : ℝ) = (n : ℝ) * ((X : ℝ) / (n : ℝ)) := by
      field_simp
    have hXne : ((X : ℝ) / (n : ℝ)) ≠ 0 :=
      div_ne_zero (by exact_mod_cast (by omega : X ≠ 0)) hnposR.ne'
    conv_lhs => rw [he]
    rw [Real.log_mul hnposR.ne' hXne]
  have hlogXle : Real.log (X : ℝ) ≤ s * Real.log (n : ℝ) := by
    have heq : s * Real.log (n : ℝ)
        = Real.log (n : ℝ) + Real.log (n : ℝ) * (s - 1) := by ring
    linarith [hlogXeq, hlogratio, heq]
  rw [div_le_div_iff₀ (pow_pos hlognpos 2) (pow_pos hlogXpos 2)]
  have hsqle : (Real.log (X : ℝ)) ^ 2 ≤ ((X : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ hlogXpos.le hlogXle 2
    rwa [mul_pow, hs2] at h
  calc (n : ℝ) * (Real.log (X : ℝ)) ^ 2
      ≤ (n : ℝ) * (((X : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsqle hnposR.le
    _ = (X : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        field_simp

/-- **Endpoint domination in the argument (Phase 219; named, not proved):**
`∀ X ℓ n ≤ X, T n ℓ ≤ T X ℓ`. This is exactly the extra input needed to
pass from the endpoint deviation at each `n` to the graded bound at `X`;
`BVChi166` controls `primT219` at each fixed argument averaged over
levels, not its monotonicity in the argument. -/
def EndpointDomination219 (T : ℕ → ℕ → ℝ) : Prop :=
  ∀ X ℓ n : ℕ, n ≤ X → T n ℓ ≤ T X ℓ

/-- **Graded in `n` with `E n` (Phase 219):** the endpoint bound
`psiAP_two_mul_prime_dev219` applied at the argument `n` itself. The
missing step to the Phase 183 graded form `E X` is domination
`primT219 n ℓ ≤ primT219 X ℓ` (and `n/log²n ≤ X/log²X`, proved above
for `n ≥ 16`). -/
theorem graded_of_endpoint219 (hpsi : psiRate173) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ∀ n ≥ X₀,
      |psiAP n (2 * ℓ) 1 - (n : ℝ) / ((2 * ℓ).totient : ℝ)| ≤
        C * (n : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (n : ℝ)) ^ 2)
          + primT219 n ℓ + 3 * Real.log (n : ℝ) :=
  psiAP_two_mul_prime_dev219 hpsi

/-- **Graded bound from endpoint + domination (Phase 219, conditional):**
under `psiRate173` and `EndpointDomination219 primT219`, for all large
`X` and prime `ℓ ≥ 3`,
`PsiAPDevBound175 X (2ℓ) 1 (Cψ·X/((ℓ−1)log²X) + primT219 X ℓ + 6 log X + K)`
with `K = 13·max(X₀,16)` absorbing `n < max(X₀,16)` via the trivial
bound. This isolates `EndpointDomination219 primT219` as the exact
remaining input for Tier A; it is not implied by `BVChi166` (endpoint,
averaged over levels) — see header. -/
theorem graded_of_endpoint219_of_domination219 (hpsi : psiRate173)
    (hdom : EndpointDomination219 primT219) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ∀ X ≥ X₀,
        PsiAPDevBound175 X (2 * ℓ) 1
          (C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)
            + primT219 X ℓ + 6 * Real.log (X : ℝ) + K) := by
  obtain ⟨Cψ, hCψ, X₀e, hend⟩ := psiAP_two_mul_prime_dev219 hpsi
  refine ⟨Cψ, hCψ, max X₀e 2, 13 * ((max X₀e 16 : ℕ) : ℝ), by positivity,
    fun ℓ hℓ hℓ3 X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  intro n hn
  obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hφpos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hlogXn : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnX)
  have hlogXnn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hKnn : (0 : ℝ) ≤ 13 * ((max X₀e 16 : ℕ) : ℝ) := by positivity
  have hCnn : 0 ≤ Cψ * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) :=
    div_nonneg (mul_nonneg hCψ.le (Nat.cast_nonneg X)) (by positivity)
  have hTnn := primT219_nonneg_of_three_le hℓ3 X
  by_cases hnN : max X₀e 16 ≤ n
  · have hendn := hend ℓ hℓ hℓ3 n (le_trans (le_max_left _ _) hnN)
    have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hnN
    have hmono := div_log_sq_mono219 hn16 hnX
    have hmonoC : Cψ * (n : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (n : ℝ)) ^ 2)
        ≤ Cψ * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) := by
      have hℓ1ne : ((ℓ : ℝ) - 1) ≠ 0 := ne_of_gt hφpos
      have hlognne : Real.log (n : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      have hlogXne : Real.log (X : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < X)))
      calc Cψ * (n : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (n : ℝ)) ^ 2)
          = (Cψ / ((ℓ : ℝ) - 1)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
            field_simp
        _ ≤ (Cψ / ((ℓ : ℝ) - 1)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hmono
              (div_nonneg hCψ.le hφpos.le)
        _ = Cψ * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) := by
            field_simp
    have hdomn : primT219 n ℓ ≤ primT219 X ℓ := hdom X ℓ n hnX
    linarith [hendn, hmonoC, hdomn, hlogXn, hlogXnn, hKnn]
  · have htriv := abs_psiAP_sub_div_le_trivial219 (q := 2 * ℓ) (by omega) 1 n
    have hnle : (n : ℝ) ≤ ((max X₀e 16 : ℕ) : ℝ) := by
      have : n ≤ max X₀e 16 := by omega
      exact_mod_cast this
    have h13 : 13 * (n : ℝ) ≤ 13 * ((max X₀e 16 : ℕ) : ℝ) := by linarith
    linarith [htriv, h13, hCnn, hTnn, hlogXnn]

end ProofGen.Erdos479
