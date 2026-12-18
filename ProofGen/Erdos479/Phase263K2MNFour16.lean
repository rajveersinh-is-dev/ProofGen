module

public import ProofGen.Erdos479.Phase240K2MNArith
public import Mathlib.FieldTheory.Galois.Abelian

/-!
# Erdős Problem 479: Phase 263 — `[ℚ(ζ₁₆, 2^{1/4}) : ℚ] = 16`

The base-2 tower at `m = 4`, `n = 16`, `k = 1`:

`K2MN 4 16 1 = ℚ(ζ₁₆, 2^{1/4}, 1) = ℚ(ζ₁₆, 2^{1/4})`.

The existing base-2 degree formula `finrank_K2MN_eq_arithTwo240`
(`Phase240K2MNArith.lean`) requires `Squarefree m, n`; it does not apply
to `m = 4`, `n = 16`.  Instead we prove the degree directly:

* `[ℚ(ζ₁₆) : ℚ] = φ(16) = 8` (`finrank_fcyc2_239`);
* `√2 ∈ ℚ(ζ₁₆)` (the element `ζ₁₆² + ζ₁₆⁻²` squares to `2`), so that
  `2^{1/4}` is a root of `X² - √2` over `ℚ(ζ₁₆)` and the relative degree
  is `≤ 2` (Lemma D1, `finrank_adjoin_radical`);
* the relative degree is not `1`: `2^{1/4} ∉ ℚ(ζ₁₆)`.  This is the core
  of the file.  If it were, `ℚ(2^{1/4})` would be an intermediate field
  of the abelian Galois extension `ℚ(ζ₁₆)/ℚ`, hence itself Galois over
  `ℚ` (`IsAbelianGalois.tower_bot`); a normal extension containing one
  root of `X⁴ - 2` contains all of them, in particular the non-real
  conjugate `i·2^{1/4}`, but `ℚ(2^{1/4}) ⊆ ℝ`.  Contradiction.

Headline: `finrank_K2MN_four_sixteen : [K2MN 4 16 1 : ℚ] = 16`.

No infinitude claim is made: Erdős 479 is **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField Topology

noncomputable section

/-! ## 1. The cyclotomic layers at `l = 16` -/

theorem lcm_four_sixteen : Nat.lcm 4 16 = 16 := by decide

theorem totient_sixteen : Nat.totient 16 = 8 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
  norm_num

/-- `[Fcyc2 4 16 1 : ℚ] = φ(16) = 8`. -/
theorem finrank_fcyc2_four_sixteen : Module.finrank ℚ (Fcyc2 4 16 1) = 8 := by
  rw [finrank_fcyc2_239 (by norm_num) (by norm_num) 1, lcm_four_sixteen, totient_sixteen]

/-- `[Fcyc2 1 16 1 : ℚ] = φ(16) = 8`. -/
theorem finrank_fcyc2_one_sixteen : Module.finrank ℚ (Fcyc2 1 16 1) = 8 := by
  rw [finrank_fcyc2_239 (by norm_num) (by norm_num) 1, Nat.lcm_one_left, totient_sixteen]

/-! ## 2. `k^{1/16} = 1` at `k = 1`, so `K2MN 4 16 1 = Fα₂ = Fcyc2⟮2^{1/4}⟯` -/

theorem kC_sixteen_one : kC 16 1 = 1 := by
  unfold kC
  simp

theorem kK_four_sixteen_one : kK 4 16 1 = 1 := by
  apply Subtype.ext
  exact kC_sixteen_one

/-- `Fα₂ = Fcyc2⟮2^{1/4}⟯` is the whole of `K2MN 4 16 1`. -/
theorem Falpha2_four_sixteen_eq_top : Falpha2 4 16 1 = ⊤ := by
  have htop : IntermediateField.adjoin (Fcyc2 4 16 1)
      ({twoK 4 16 1, kK 4 16 1} : Set (K2MN 4 16 1)) = ⊤ :=
    adjoin_fcyc2_twoK_kK_eq_top (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  have hle : IntermediateField.adjoin (Fcyc2 4 16 1)
      ({twoK 4 16 1, kK 4 16 1} : Set (K2MN 4 16 1)) ≤ Falpha2 4 16 1 := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    · rw [kK_four_sixteen_one]
      exact one_mem _
  rw [htop] at hle
  exact top_le_iff.mp hle

/-! ## 3. `√2 ∈ Fcyc2 4 16 1` -/

/-- `√2` inside `Fcyc2 4 16 1`, realised as `ζ₁₆² + ζ₁₆⁻²` (a square root of
`2`, since `(ζ² + ζ⁻²)² = ζ⁴ + 2 + ζ⁻⁴` and `ζ⁸ = -1`). -/
noncomputable def sqTwoF : Fcyc2 4 16 1 :=
  ⟨zeta2K 4 16 1 ^ 2 + (zeta2K 4 16 1 ^ 2)⁻¹,
    add_mem (pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 16 1} :
      Set (K2MN 4 16 1)) (Set.mem_singleton _)) 2)
      (inv_mem (pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 16 1} :
        Set (K2MN 4 16 1)) (Set.mem_singleton _)) 2))⟩

theorem zeta2K_four_sixteen_ne_zero : zeta2K 4 16 1 ≠ 0 :=
  (zeta2K_prim (by norm_num) (by norm_num) 1).ne_zero (by norm_num)

/-- `ζ₁₆⁸ = -1`. -/
theorem zeta2K_four_sixteen_pow_eight : zeta2K 4 16 1 ^ 8 = -1 := by
  have hζ := zeta2K_prim (m := 4) (n := 16) (by norm_num) (by norm_num) (1 : ℤ)
  have hsq : (zeta2K 4 16 1 ^ 8) ^ 2 = 1 := by
    rw [← pow_mul, show 8 * 2 = 16 by norm_num]
    exact hζ.pow_eq_one
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  · exact h

/-- `ζ₁₆⁴ + ζ₁₆⁻⁴ = 0`. -/
theorem zeta2K_four_sixteen_pow_four_add_inv :
    zeta2K 4 16 1 ^ 4 + (zeta2K 4 16 1 ^ 4)⁻¹ = 0 := by
  have h4ne : zeta2K 4 16 1 ^ 4 ≠ 0 := pow_ne_zero 4 zeta2K_four_sixteen_ne_zero
  have hmul : (zeta2K 4 16 1 ^ 4 + (zeta2K 4 16 1 ^ 4)⁻¹) * zeta2K 4 16 1 ^ 4 = 0 := by
    calc (zeta2K 4 16 1 ^ 4 + (zeta2K 4 16 1 ^ 4)⁻¹) * zeta2K 4 16 1 ^ 4
        = zeta2K 4 16 1 ^ 4 * zeta2K 4 16 1 ^ 4 +
            (zeta2K 4 16 1 ^ 4)⁻¹ * zeta2K 4 16 1 ^ 4 := by ring
      _ = zeta2K 4 16 1 ^ 8 + 1 := by
            rw [show zeta2K 4 16 1 ^ 4 * zeta2K 4 16 1 ^ 4 =
              zeta2K 4 16 1 ^ 8 by ring, inv_mul_cancel₀ h4ne]
      _ = 0 := by rw [zeta2K_four_sixteen_pow_eight]; ring
  exact (mul_eq_zero.mp hmul).resolve_right h4ne

theorem sqTwoF_sq : sqTwoF ^ 2 = 2 := by
  apply Subtype.ext
  show (zeta2K 4 16 1 ^ 2 + (zeta2K 4 16 1 ^ 2)⁻¹) ^ 2 =
    ((2 : Fcyc2 4 16 1) : K2MN 4 16 1)
  have h2 : ((2 : Fcyc2 4 16 1) : K2MN 4 16 1) = 2 := rfl
  rw [h2]
  have hmain : (zeta2K 4 16 1 ^ 2 + (zeta2K 4 16 1 ^ 2)⁻¹) ^ 2 =
      zeta2K 4 16 1 ^ 4 + (zeta2K 4 16 1 ^ 4)⁻¹ + 2 := by
    have hζ0 : zeta2K 4 16 1 ≠ 0 := zeta2K_four_sixteen_ne_zero
    field_simp
    ring
  rw [hmain, zeta2K_four_sixteen_pow_four_add_inv]
  norm_num

theorem sqTwoF_pow_four : sqTwoF ^ 4 = (2 : Fcyc2 4 16 1) ^ 2 := by
  rw [show sqTwoF ^ 4 = (sqTwoF ^ 2) ^ 2 by ring, sqTwoF_sq]

/-! ## 4. `[Fα₂ : Fcyc2] ≤ 2` -/

/-- Upper bound on the relative degree via Lemma D1
(`finrank_adjoin_radical`): `(√2)^4 = 2^2`, so the `sInf` order is at most `2`. -/
theorem finrank_falpha2_four_sixteen_le_two :
    Module.finrank (Fcyc2 4 16 1) (Falpha2 4 16 1) ≤ 2 := by
  have hζ16 : IsPrimitiveRoot (zeta2K 4 16 1) 16 :=
    zeta2K_prim (by norm_num) (by norm_num) 1
  have hmem4 : zeta2K 4 16 1 ^ 4 ∈ Fcyc2 4 16 1 :=
    pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 16 1} : Set (K2MN 4 16 1))
      (Set.mem_singleton _)) 4
  have hη : IsPrimitiveRoot (⟨zeta2K 4 16 1 ^ 4, hmem4⟩ : Fcyc2 4 16 1) 4 := by
    have h4 : IsPrimitiveRoot (zeta2K 4 16 1 ^ 4) 4 :=
      hζ16.pow (by norm_num : 0 < 16) (by norm_num : 16 = 4 * 4)
    refine ⟨?_, ?_⟩
    · apply Subtype.ext
      simpa using h4.pow_eq_one
    · intro j hj
      apply h4.dvd_of_pow_eq_one
      have h := congrArg Subtype.val hj
      simpa using h
  have hαint : IsIntegral (Fcyc2 4 16 1) (twoK 4 16 1) :=
    (isIntegral_twoK_int (m := 4) (n := 16) (by norm_num) 1).tower_top
  have hαN : (twoK 4 16 1) ^ 4 =
      algebraMap (Fcyc2 4 16 1) (K2MN 4 16 1) (2 : Fcyc2 4 16 1) := by
    rw [twoK_pow (m := 4) (by norm_num)]
    exact (map_ofNat (algebraMap (Fcyc2 4 16 1) (K2MN 4 16 1)) 2).symm
  have hdeg := finrank_adjoin_radical (F := Fcyc2 4 16 1) (E := K2MN 4 16 1)
    hαint hαN (by norm_num) (by norm_num : (2 : Fcyc2 4 16 1) ≠ 0)
    ⟨zeta2K 4 16 1 ^ 4, hmem4⟩ hη
  show Module.finrank (Fcyc2 4 16 1) (Falpha2 4 16 1) ≤ 2
  rw [show Falpha2 4 16 1 =
      IntermediateField.adjoin (Fcyc2 4 16 1) {twoK 4 16 1} from rfl, hdeg]
  exact Nat.sInf_le ⟨by norm_num, sqTwoF, sqTwoF_pow_four⟩

/-! ## 5. `[Fα₂ : Fcyc2] = 2`: `2` is not a fourth power in `ℚ(ζ₁₆)`

If `[Fα₂ : Fcyc2] = 1` then `2^{1/4} ∈ Fcyc2`, so `2 = (2^{1/4})^4` is a
fourth power in `Fcyc2 = ℚ(ζ₁₆) ⊆ ℂ`.  That is impossible: the quartic
Galois obstruction `false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one`
(Phase 72) at `N = 16`, `k = 2` (with `sqfInt 2 = 2 ∉ {±1}`) forbids a
fourth root of `2` in `ℚ(ζ₁₆)`. -/

/-- `sqfInt 2 = 2`. -/
theorem sqfInt_two : sqfInt 2 = 2 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using Nat.prime_two.squarefree)

/-- `2` is not a fourth power in `Fcyc2 4 16 1 = ℚ(ζ₁₆)`. -/
theorem not_exists_pow_four_two_fcyc2 :
    ¬ ∃ x : Fcyc2 4 16 1, x ^ 4 = algebraMap ℚ (Fcyc2 4 16 1) (2 : ℚ) := by
  rintro ⟨x, hx⟩
  have hxC : ((x : K2MN 4 16 1) : ℂ) ∈ cycloAdj (zeta2C 16) := by
    have h := coe_mem_cycloAdj_zeta2C_of_mem_fcyc2 x.2
    rwa [lcm_four_sixteen] at h
  have hx4 : (((x : K2MN 4 16 1) : ℂ)) ^ 4 = (2 : ℂ) := by
    have h := congrArg (fun w : Fcyc2 4 16 1 => (((w : K2MN 4 16 1) : ℂ))) hx
    rw [map_ofNat (algebraMap ℚ (Fcyc2 4 16 1))] at h
    rw [IntermediateField.coe_pow, IntermediateField.coe_pow] at h
    -- the remaining double coercion of `2` is the composite algebra map
    refine h.trans ?_
    exact map_ofNat ((algebraMap (K2MN 4 16 1) ℂ).comp
      (algebraMap (Fcyc2 4 16 1) (K2MN 4 16 1))) 2
  exact false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one (N := 16) (by norm_num)
    (zeta2C_prim (by norm_num)) (k := 2) (by norm_num) hxC hx4
    (by rw [sqfInt_two]; norm_num) (by rw [sqfInt_two]; norm_num)

/-- **Lower bound:** `[Fα₂ : Fcyc2] ≠ 1`. -/
theorem finrank_falpha2_four_sixteen_ne_one :
    Module.finrank (Fcyc2 4 16 1) (Falpha2 4 16 1) ≠ 1 := by
  intro h1
  have hbot : Falpha2 4 16 1 = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
  have hmem : (twoFa 4 16 1 : K2MN 4 16 1) ∈
      (⊥ : IntermediateField (Fcyc2 4 16 1) (K2MN 4 16 1)) := by
    rw [← hbot]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  refine not_exists_pow_four_two_fcyc2 ⟨c, ?_⟩
  have hcval : ((c : K2MN 4 16 1)) = twoK 4 16 1 := by
    simpa [twoFa] using hc
  apply Subtype.ext
  show (c : K2MN 4 16 1) ^ 4 = ((2 : K2MN 4 16 1))
  rw [hcval, twoK_pow (m := 4) (by norm_num)]

/-- `[Fα₂ : Fcyc2] = 2` (upper bound `≤ 2` plus `≠ 1`, `≠ 0`). -/
theorem finrank_falpha2_four_sixteen :
    Module.finrank (Fcyc2 4 16 1) (Falpha2 4 16 1) = 2 := by
  have hle := finrank_falpha2_four_sixteen_le_two
  have hne := finrank_falpha2_four_sixteen_ne_one
  -- finiteness of the relative extension, made explicit to avoid a typeclass timeout
  haveI : FiniteDimensional (Fcyc2 4 16 1) (Falpha2 4 16 1) :=
    IntermediateField.adjoin.finiteDimensional (K := Fcyc2 4 16 1) (L := K2MN 4 16 1)
      (x := twoK 4 16 1) ((isIntegral_twoK_int (m := 4) (n := 16) (by norm_num) 1).tower_top)
  -- `[Fα₂ : Fcyc2] ≥ [⊥ : Fcyc2] = 1`
  have hpos : 0 < Module.finrank (Fcyc2 4 16 1) (Falpha2 4 16 1) := by
    have h1 : Module.finrank (Fcyc2 4 16 1)
        (⊥ : IntermediateField (Fcyc2 4 16 1) (K2MN 4 16 1)) ≤
        Module.finrank (Fcyc2 4 16 1) (Falpha2 4 16 1) :=
      IntermediateField.finrank_le_of_le_right (E := Falpha2 4 16 1) (F := ⊥) bot_le
    rwa [IntermediateField.finrank_bot] at h1
  omega

/-! ## 6. Headline: `[K2MN 4 16 1 : ℚ] = 16` -/

/-- `[K2MN 4 16 1 : ℚ] = [Fcyc2 : ℚ] · [K2MN : Fcyc2] = 8 · 2 = 16`. -/
theorem finrank_K2MN_four_sixteen : Module.finrank ℚ (K2MN 4 16 1) = 16 := by
  haveI : IsScalarTower ℚ (Fcyc2 4 16 1) (K2MN 4 16 1) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hmul : Module.finrank ℚ (Fcyc2 4 16 1) *
      Module.finrank (Fcyc2 4 16 1) (K2MN 4 16 1) =
      Module.finrank ℚ (K2MN 4 16 1) :=
    Module.finrank_mul_finrank ℚ (Fcyc2 4 16 1) (K2MN 4 16 1)
  have hstep : Module.finrank (Fcyc2 4 16 1) (K2MN 4 16 1) = 2 := by
    rw [← IntermediateField.finrank_top', ← Falpha2_four_sixteen_eq_top]
    exact finrank_falpha2_four_sixteen
  rw [finrank_fcyc2_four_sixteen, hstep] at hmul
  norm_num at hmul
  exact hmul.symm

end

end ProofGen.Erdos479
