module

public import ProofGen.Erdos479.Phase264QuarticDensity

/-!
# Erdős Problem 479: Phase 265 — the quartic modulus family at `M = 5`

This file is the `M = 5` step of the quartic-modulus development
(`Phase264QuarticDensity.lean` is the `M = 1` / `M = 3` template).  At an odd
modulus `M` the relevant fields are

`ℚ(ζ_{16M}) = Fcyc2 1 (16M) 1`, `K2MN 4 (16M) 1 = ℚ(ζ_{16M}, 2^{1/4})`,

and the exact Chebotarev density of the quartic filter
`{p : p ≡ 1 (16), p ≡ 2 (M), 2^{p/4} ≠ 1}` is `1/(2φ(16M))`.

## 1. What is proved here

* `finrank_K2MN_four_eighty265 : [K2MN 4 80 1 : ℚ] = 64`, the Phase 263
  template at `n = 80`: `[ℚ(ζ₈₀) : ℚ] = φ(80) = 32`, `√2 ∈ ℚ(ζ₈₀)`,
  `2^{1/4} ∉ ℚ(ζ₈₀)` (Phase 72 obstruction at `N = 80`), hence the relative
  degree is `2` and the total is `32 · 2 = 64 = 2φ(80)`.

  **Deviation from the brief, documented:** the task brief asked for
  `128 = 4φ(80)`.  The pattern established by the machine-checked templates is
  `[K2MN 4 (16M) 1 : ℚ] = 2φ(16M)`, not `4φ(16M)`:
  `[K2MN 4 16 1] = 16 = 2·8` (`Phase263K2MNFour16.lean`) and
  `[K2MN 4 48 1] = 32 = 2·16` (`Phase264QuarticDensity.lean` §5).  The reason is
  that `(2^{1/4})^4 = 2^2` and `√2 ∈ ℚ(ζ_{16M})` for every `M` (as `8 ∣ 16M`
  when `M` is odd), so Lemma D1 bounds the relative degree by `2`; the value `4`
  would require `√2 ∉ ℚ(ζ_{16M})`.  `RES_QUARTIC.md` §4.1 states the same
  `|Gal(F/ℚ)| = 2φ(16M)`.  The exact density of the quartic filter is
  correspondingly `1/(2φ(16M))` (`RES_QUARTIC.md` §4.2), i.e. `1/64` at
  `M = 5`, not `1/(4φ)`.

* Split characterizations and θ-densities at `n = 80`:
  `splitCompletely (Fcyc2 1 80 1) p ↔ 80 ∣ p - 1`,
  `exists_exception_set_K2MN_four_eighty265` (for `p` outside a finite set,
  `p` splits in `K2MN 4 80 1` iff `p ≡ 1 (80)` and `2^{p/4} = 1`),
  `theta_fcyc_one_eighty265 : θ_{ℚ(ζ₈₀)}(x)/x → 1/32`,
  `theta_K2MN_four_eighty265 : θ_{K2MN 4 80 1}(x)/x → 1/64`.

* The **admissible core** `quarticSetFive265` of the modulus-`5` filter: primes
  `p ≡ 1 (16)` with `p ≢ 1 (5)` and `2^{p/4} ≠ 1`.  Its exact set identity is
  `{p ≡ 1 (16)} ∖ ({p ≡ 1 (80)} ∪ {p ≡ 1 (16), 2^{p/4} = 1})` (the `M = 3`
  shape with `3 → 5`), its θ-density is `1/8 - 1/32 - 1/16 + 1/64 = 3/64`, and
  its reciprocal sum diverges (`tendsto_quarticRecip265_atTop`).

* `admRecipDivergesFour_neg_pow265 : AdmRecipDivergesFour (-1024)` and
  `mainDivergesFour_neg_pow265 : MainDivergesFour (-1024)`, where
  `-1024 = -2^10 = -4^5`: the `i = 10` member (`oddPartN 10 = 5`) of the
  `i ≡ 2 (mod 4)` family.  This needs only `p ≢ 1 (5)` for admissibility
  (`admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_forall_mod_ne_one265`),
  which the core provides.

  **Deviation from the brief, documented:** the brief's target was
  `MainDivergesFour (-(4^8))`.  By the exact relation
  `quarticNonResidueTwoAPDiverges_iff_forall_oddPartN264` the family parameter is
  `i` in `-2^i` with `i ≡ 2 (mod 4)` and `oddPartN i = i / 2`; the next such `i`
  after `6` with `oddPartN i = 5` is `i = 10`, giving `-2^10 = -1024 = -(4^5)`,
  not `-(4^8)`.  (`-(4^8) = -2^16` corresponds to `i = 16`, `oddPartN 16 = 1`, the
  `M = 1` case, and `i ≡ 0 (mod 4)`, which is Phase 258's unconditional
  `mainDivergesFour_neg_two_pow_of_four_dvd` family, not the `M = 5` step.)

## 2. What is NOT proved here: `QuarticAPAt 5`

`QuarticAPAt 5` is the divergence over `{p ≡ 1 (16), p ≡ 2 (5), 2^{p/4} ≠ 1}`.
The residue `2` is a generator of `(ℤ/5)ˣ` of order `4` (`2 % 5 ≠ (5-1) % 5`:
`two_mod_five_ne_neg_one265`), unlike `M = 3` where `2 ≡ -1` has order `2`.
A Boolean combination of split sets of number fields can only see the
condition `p ≡ 1 (mod 5)` (split sets are `{p : p ≡ 1 (mod d)}`-type
conditions; see `RES_QUARTIC.md` §4.2), while the class `{2}` is neither a
subgroup coset of `(ℤ/5)ˣ` nor separating from `{3}`: no such combination
equals `{p ≡ 2 (5)}`.  Consequently the θ-density of the `QuarticAPAt 5` set is
not derivable from the tree's PIT assets, which is exactly the `a = 2`
Hecke/Chebotarev wall of `RES_QUARTIC.md` §4.  The set proved here is strictly
larger (`p ≢ 1 (5)` instead of `p ≡ 2 (5)`), so its divergence does **not**
give `QuarticAPAt 5`; that statement remains open.

Erdős 479 remains **OPEN**: no infinitude of `A k` is claimed.
-/

@[expose] public section

open Filter
open Classical
open scoped Topology

namespace ProofGen.Erdos479

/-! ## 1. `[K2MN 4 80 1 : ℚ] = 64 = 2φ(80)`

The Phase 263 template at `n = 80` (see the module docstring for the
documented deviation from the brief's `4φ(80) = 128`). -/

noncomputable section

open Polynomial
open scoped NumberField

theorem lcm_four_eighty265 : Nat.lcm 4 80 = 80 := by decide

theorem totient_eighty265 : Nat.totient 80 = 32 := by decide

/-- `[Fcyc2 4 80 1 : ℚ] = φ(80) = 32`. -/
theorem finrank_fcyc2_four_eighty265 : Module.finrank ℚ (Fcyc2 4 80 1) = 32 := by
  rw [finrank_fcyc2_239 (by norm_num) (by norm_num) 1, lcm_four_eighty265,
    totient_eighty265]

theorem kC_eighty_one265 : kC 80 1 = 1 := by
  unfold kC
  simp

theorem kK_four_eighty_one265 : kK 4 80 1 = 1 := by
  apply Subtype.ext
  exact kC_eighty_one265

/-- `Fα₂ = Fcyc2⟮2^{1/4}⟯` is the whole of `K2MN 4 80 1`. -/
theorem Falpha2_four_eighty_eq_top265 : Falpha2 4 80 1 = ⊤ := by
  have htop : IntermediateField.adjoin (Fcyc2 4 80 1)
      ({twoK 4 80 1, kK 4 80 1} : Set (K2MN 4 80 1)) = ⊤ :=
    adjoin_fcyc2_twoK_kK_eq_top (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  have hle : IntermediateField.adjoin (Fcyc2 4 80 1)
      ({twoK 4 80 1, kK 4 80 1} : Set (K2MN 4 80 1)) ≤ Falpha2 4 80 1 := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    · rw [kK_four_eighty_one265]
      exact one_mem _
  rw [htop] at hle
  exact top_le_iff.mp hle

/-- `√2` inside `Fcyc2 4 80 1`, realised as `ζ₈₀¹⁰ + ζ₈₀⁻¹⁰` (`ζ₈₀¹⁰` is a primitive
8th root of unity, so its square plus inverse square is `0 + 2`). -/
noncomputable def sqTwoF80_265 : Fcyc2 4 80 1 :=
  ⟨zeta2K 4 80 1 ^ 10 + (zeta2K 4 80 1 ^ 10)⁻¹,
    add_mem (pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 80 1} :
      Set (K2MN 4 80 1)) (Set.mem_singleton _)) 10)
      (inv_mem (pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 80 1} :
        Set (K2MN 4 80 1)) (Set.mem_singleton _)) 10))⟩

theorem zeta2K_four_eighty_ne_zero265 : zeta2K 4 80 1 ≠ 0 :=
  (zeta2K_prim (by norm_num) (by norm_num) 1).ne_zero (by norm_num)

/-- `ζ₈₀⁴⁰ = -1`. -/
theorem zeta2K_four_eighty_pow_forty265 : zeta2K 4 80 1 ^ 40 = -1 := by
  have hζ := zeta2K_prim (m := 4) (n := 80) (by norm_num) (by norm_num) (1 : ℤ)
  have hsq : (zeta2K 4 80 1 ^ 40) ^ 2 = 1 := by
    rw [← pow_mul, show 40 * 2 = 80 by norm_num]
    exact hζ.pow_eq_one
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  · exact h

/-- `ζ₈₀²⁰ + ζ₈₀⁻²⁰ = 0`. -/
theorem zeta2K_four_eighty_pow_twenty_add_inv265 :
    zeta2K 4 80 1 ^ 20 + (zeta2K 4 80 1 ^ 20)⁻¹ = 0 := by
  have h20ne : zeta2K 4 80 1 ^ 20 ≠ 0 := pow_ne_zero 20 zeta2K_four_eighty_ne_zero265
  have hmul : (zeta2K 4 80 1 ^ 20 + (zeta2K 4 80 1 ^ 20)⁻¹) * zeta2K 4 80 1 ^ 20 = 0 := by
    calc (zeta2K 4 80 1 ^ 20 + (zeta2K 4 80 1 ^ 20)⁻¹) * zeta2K 4 80 1 ^ 20
        = zeta2K 4 80 1 ^ 20 * zeta2K 4 80 1 ^ 20 +
            (zeta2K 4 80 1 ^ 20)⁻¹ * zeta2K 4 80 1 ^ 20 := by ring
      _ = zeta2K 4 80 1 ^ 40 + 1 := by
            rw [show zeta2K 4 80 1 ^ 20 * zeta2K 4 80 1 ^ 20 =
              zeta2K 4 80 1 ^ 40 by ring, inv_mul_cancel₀ h20ne]
      _ = 0 := by rw [zeta2K_four_eighty_pow_forty265]; ring
  exact (mul_eq_zero.mp hmul).resolve_right h20ne

theorem sqTwoF80_sq265 : sqTwoF80_265 ^ 2 = 2 := by
  apply Subtype.ext
  show (zeta2K 4 80 1 ^ 10 + (zeta2K 4 80 1 ^ 10)⁻¹) ^ 2 =
    ((2 : Fcyc2 4 80 1) : K2MN 4 80 1)
  have h2 : ((2 : Fcyc2 4 80 1) : K2MN 4 80 1) = 2 := rfl
  rw [h2]
  have hmain : (zeta2K 4 80 1 ^ 10 + (zeta2K 4 80 1 ^ 10)⁻¹) ^ 2 =
      zeta2K 4 80 1 ^ 20 + (zeta2K 4 80 1 ^ 20)⁻¹ + 2 := by
    have hζ0 : zeta2K 4 80 1 ≠ 0 := zeta2K_four_eighty_ne_zero265
    field_simp
    ring
  rw [hmain, zeta2K_four_eighty_pow_twenty_add_inv265]
  norm_num

theorem sqTwoF80_pow_four265 : sqTwoF80_265 ^ 4 = (2 : Fcyc2 4 80 1) ^ 2 := by
  rw [show sqTwoF80_265 ^ 4 = (sqTwoF80_265 ^ 2) ^ 2 by ring, sqTwoF80_sq265]

/-- Upper bound on `[Fα₂ : Fcyc2]` at `n = 80` via Lemma D1: `(√2)^4 = 2^2`. -/
theorem finrank_falpha2_four_eighty_le_two265 :
    Module.finrank (Fcyc2 4 80 1) (Falpha2 4 80 1) ≤ 2 := by
  have hζ80 : IsPrimitiveRoot (zeta2K 4 80 1) 80 :=
    zeta2K_prim (by norm_num) (by norm_num) 1
  have hmem20 : zeta2K 4 80 1 ^ 20 ∈ Fcyc2 4 80 1 :=
    pow_mem (IntermediateField.subset_adjoin ℚ ({zeta2K 4 80 1} : Set (K2MN 4 80 1))
      (Set.mem_singleton _)) 20
  have hη : IsPrimitiveRoot (⟨zeta2K 4 80 1 ^ 20, hmem20⟩ : Fcyc2 4 80 1) 4 := by
    have h4 : IsPrimitiveRoot (zeta2K 4 80 1 ^ 20) 4 :=
      hζ80.pow (by norm_num : 0 < 80) (by norm_num : 80 = 4 * 20)
    refine ⟨?_, ?_⟩
    · apply Subtype.ext
      simpa using h4.pow_eq_one
    · intro j hj
      apply h4.dvd_of_pow_eq_one
      have h := congrArg Subtype.val hj
      simpa using h
  have hαint : IsIntegral (Fcyc2 4 80 1) (twoK 4 80 1) :=
    (isIntegral_twoK_int (m := 4) (n := 80) (by norm_num) 1).tower_top
  have hαN : (twoK 4 80 1) ^ 4 =
      algebraMap (Fcyc2 4 80 1) (K2MN 4 80 1) (2 : Fcyc2 4 80 1) := by
    rw [twoK_pow (m := 4) (by norm_num)]
    exact (map_ofNat (algebraMap (Fcyc2 4 80 1) (K2MN 4 80 1)) 2).symm
  have hdeg := finrank_adjoin_radical (F := Fcyc2 4 80 1) (E := K2MN 4 80 1)
    hαint hαN (by norm_num) (by norm_num : (2 : Fcyc2 4 80 1) ≠ 0)
    ⟨zeta2K 4 80 1 ^ 20, hmem20⟩ hη
  show Module.finrank (Fcyc2 4 80 1) (Falpha2 4 80 1) ≤ 2
  rw [show Falpha2 4 80 1 =
      IntermediateField.adjoin (Fcyc2 4 80 1) {twoK 4 80 1} from rfl, hdeg]
  exact Nat.sInf_le ⟨by norm_num, sqTwoF80_265, sqTwoF80_pow_four265⟩

/-- `2` is not a fourth power in `Fcyc2 4 80 1 = ℚ(ζ₈₀)` (Phase 72 obstruction at
`N = 80`). -/
theorem not_exists_pow_four_two_fcyc2_eighty265 :
    ¬ ∃ x : Fcyc2 4 80 1, x ^ 4 = algebraMap ℚ (Fcyc2 4 80 1) (2 : ℚ) := by
  rintro ⟨x, hx⟩
  have hxC : ((x : K2MN 4 80 1) : ℂ) ∈ cycloAdj (zeta2C 80) := by
    have h := coe_mem_cycloAdj_zeta2C_of_mem_fcyc2 x.2
    rwa [lcm_four_eighty265] at h
  have hx4 : (((x : K2MN 4 80 1) : ℂ)) ^ 4 = (2 : ℂ) := by
    have h := congrArg (fun w : Fcyc2 4 80 1 => (((w : K2MN 4 80 1) : ℂ))) hx
    rw [map_ofNat (algebraMap ℚ (Fcyc2 4 80 1))] at h
    rw [IntermediateField.coe_pow, IntermediateField.coe_pow] at h
    refine h.trans ?_
    exact map_ofNat ((algebraMap (K2MN 4 80 1) ℂ).comp
      (algebraMap (Fcyc2 4 80 1) (K2MN 4 80 1))) 2
  exact false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one (N := 80) (by norm_num)
    (zeta2C_prim (by norm_num)) (k := 2) (by norm_num) hxC hx4
    (by rw [sqfInt_two]; norm_num) (by rw [sqfInt_two]; norm_num)

/-- Lower bound: `[Fα₂ : Fcyc2] ≠ 1` at `n = 80`. -/
theorem finrank_falpha2_four_eighty_ne_one265 :
    Module.finrank (Fcyc2 4 80 1) (Falpha2 4 80 1) ≠ 1 := by
  intro h1
  have hbot : Falpha2 4 80 1 = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
  have hmem : (twoFa 4 80 1 : K2MN 4 80 1) ∈
      (⊥ : IntermediateField (Fcyc2 4 80 1) (K2MN 4 80 1)) := by
    rw [← hbot]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  refine not_exists_pow_four_two_fcyc2_eighty265 ⟨c, ?_⟩
  have hcval : ((c : K2MN 4 80 1)) = twoK 4 80 1 := by
    simpa [twoFa] using hc
  apply Subtype.ext
  show (c : K2MN 4 80 1) ^ 4 = ((2 : K2MN 4 80 1))
  rw [hcval, twoK_pow (m := 4) (by norm_num)]

/-- `[Fα₂ : Fcyc2] = 2` at `n = 80`. -/
theorem finrank_falpha2_four_eighty265 :
    Module.finrank (Fcyc2 4 80 1) (Falpha2 4 80 1) = 2 := by
  have hle := finrank_falpha2_four_eighty_le_two265
  have hne := finrank_falpha2_four_eighty_ne_one265
  haveI : FiniteDimensional (Fcyc2 4 80 1) (Falpha2 4 80 1) :=
    IntermediateField.adjoin.finiteDimensional (K := Fcyc2 4 80 1) (L := K2MN 4 80 1)
      (x := twoK 4 80 1) ((isIntegral_twoK_int (m := 4) (n := 80) (by norm_num) 1).tower_top)
  have hpos : 0 < Module.finrank (Fcyc2 4 80 1) (Falpha2 4 80 1) := by
    have h1 : Module.finrank (Fcyc2 4 80 1)
        (⊥ : IntermediateField (Fcyc2 4 80 1) (K2MN 4 80 1)) ≤
        Module.finrank (Fcyc2 4 80 1) (Falpha2 4 80 1) :=
      IntermediateField.finrank_le_of_le_right (E := Falpha2 4 80 1) (F := ⊥) bot_le
    rwa [IntermediateField.finrank_bot] at h1
  omega

/-- **`[K2MN 4 80 1 : ℚ] = [ℚ(ζ₈₀) : ℚ] · [K2MN : ℚ(ζ₈₀)] = 32 · 2 = 64`**
(`= 2φ(80)`; see the module docstring for why this is not `4φ(80) = 128`). -/
theorem finrank_K2MN_four_eighty265 : Module.finrank ℚ (K2MN 4 80 1) = 64 := by
  haveI : IsScalarTower ℚ (Fcyc2 4 80 1) (K2MN 4 80 1) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hmul : Module.finrank ℚ (Fcyc2 4 80 1) *
      Module.finrank (Fcyc2 4 80 1) (K2MN 4 80 1) =
      Module.finrank ℚ (K2MN 4 80 1) :=
    Module.finrank_mul_finrank ℚ (Fcyc2 4 80 1) (K2MN 4 80 1)
  have hstep : Module.finrank (Fcyc2 4 80 1) (K2MN 4 80 1) = 2 := by
    rw [← IntermediateField.finrank_top', ← Falpha2_four_eighty_eq_top265]
    exact finrank_falpha2_four_eighty265
  rw [finrank_fcyc2_four_eighty265, hstep] at hmul
  norm_num at hmul
  exact hmul.symm

end

/-! ## 2. Split characterizations at `ℚ(ζ₈₀)` and `K2MN 4 80 1` -/

/-- `[Fcyc2 1 80 1 : ℚ] = φ(80) = 32`. -/
theorem finrank_fcyc2_one_eighty265 : Module.finrank ℚ (Fcyc2 1 80 1) = 32 := by
  rw [finrank_fcyc2_239 (by norm_num) (by norm_num) 1, Nat.lcm_one_left, totient_eighty265]

/-- **Cyclotomic split characterisation at `ℚ(ζ₈₀)`:** for a prime `p ∤ 80`,
`p` splits completely in `Fcyc2 1 80 1 = ℚ(ζ₈₀)` iff `p ≡ 1 (mod 80)`. -/
theorem splitCompletely_fcyc_one_eighty265 {p : ℕ} (hp : p.Prime) (hpl : ¬ p ∣ 80) :
    splitCompletely (Fcyc2 1 80 1) p ↔ 80 ∣ p - 1 := by
  haveI : NumberField (Fcyc2 1 80 1) := numberField_fcyc2 (by norm_num) (by norm_num) 1
  have hpl' : ¬ p ∣ Nat.lcm 1 80 := by rwa [Nat.lcm_one_left]
  have key := forall_ramificationInertia_fcyc2_iff (m := 1) (n := 80) (k := 1)
    (by norm_num) (by norm_num) hp hpl'
  constructor
  · rintro ⟨-, hall⟩
    exact key.mp fun 𝔓 h𝔓 hlie =>
      hall 𝔓 h𝔓 ((mem_liesOver_span_iff (Fcyc2 1 80 1) hp h𝔓).mp hlie)
  · intro h
    exact ⟨hp, fun 𝔓 h𝔓 hmem =>
      key.mpr h 𝔓 h𝔓 ((mem_liesOver_span_iff (Fcyc2 1 80 1) hp h𝔓).mpr hmem)⟩

/-- Membership in the split set of `ℚ(ζ₈₀)`, arithmetically. -/
theorem mem_splitPrimesLe_fcyc_one_eighty265 {p X : ℕ} (hp : p.Prime) (hpl : ¬ p ∣ 80) :
    p ∈ splitPrimesLe (Fcyc2 1 80 1) X ↔ p ≤ X ∧ 80 ∣ p - 1 := by
  rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨-, hX⟩, -, hs⟩
    exact ⟨hX, (splitCompletely_fcyc_one_eighty265 hp hpl).mp hs⟩
  · rintro ⟨hX, h80⟩
    exact ⟨⟨hp.pos, hX⟩, hp, (splitCompletely_fcyc_one_eighty265 hp hpl).mpr h80⟩

/-- From `80 ∣ p - 1` deduce `p % 80 = 1`. -/
theorem mod_eighty_eq_one_of_dvd265 {p : ℕ} (hp : p.Prime) (h : 80 ∣ p - 1) :
    p % 80 = 1 := by
  obtain ⟨q, hq⟩ := h
  have hp1 : 1 ≤ p := hp.one_le
  have hpeq : p = 80 * q + 1 := by omega
  rw [hpeq, Nat.mul_add_mod]

/-- **Finite exception set for `K2MN 4 80 1`:** for every prime `p` outside `E`
(and `2 ∈ E`), `p` splits completely in `ℚ(ζ₈₀, 2^{1/4})` iff `p ≡ 1 (mod 80)`
and `2` is a fourth power mod `p`. -/
theorem exists_exception_set_K2MN_four_eighty265 :
    ∃ E : Finset ℕ, 2 ∈ E ∧ ∀ {p : ℕ}, p.Prime → p ∉ E →
      (splitCompletely (K2MN 4 80 1) p ↔ p % 80 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1) := by
  haveI : NumberField (K2MN 4 80 1) :=
    numberField_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  haveI : NumberField (Fcyc2 4 80 1) := numberField_fcyc2 (by norm_num) (by norm_num) 1
  haveI : NumberField (Falpha2 4 80 1) :=
    numberField_falpha2 (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  obtain ⟨dα, dβ, hdα0, hdβ0, hiff⟩ :=
    splitCompletely_K2MN_iff_level240 (m := 4) (n := 80) (k := 1)
      (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  refine ⟨(2 * Nat.lcm 4 80).primeFactors ∪ (1 : ℤ).natAbs.primeFactors ∪
    (Algebra.norm ℤ dα).natAbs.primeFactors ∪ (Algebra.norm ℤ dβ).natAbs.primeFactors ∪
    (NumberField.discr (K2MN 4 80 1)).natAbs.primeFactors, ?_, ?_⟩
  · simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 _, by norm_num⟩))))
  · intro p hp hpE
    simp only [Finset.mem_union, not_or] at hpE
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hpE
    have hlcm : (2 * Nat.lcm 4 80) ≠ 0 := by norm_num
    have hkabs : (1 : ℤ).natAbs ≠ 0 := by norm_num
    have hα0 : (Algebra.norm ℤ dα).natAbs ≠ 0 := fun h =>
      algebraNorm_ringOfIntegers_ne_zero_240 hdα0 (Int.natAbs_eq_zero.mp h)
    have hβ0 : (Algebra.norm ℤ dβ).natAbs ≠ 0 := fun h =>
      algebraNorm_ringOfIntegers_ne_zero_240 hdβ0 (Int.natAbs_eq_zero.mp h)
    have hdisc0 : (NumberField.discr (K2MN 4 80 1)).natAbs ≠ 0 := fun h =>
      NumberField.discr_ne_zero (K2MN 4 80 1) (Int.natAbs_eq_zero.mp h)
    have hsp := hiff hp
      (fun hd => h1 (Nat.mem_primeFactors.mpr ⟨hp, hd, hlcm⟩))
      (fun hd => h2 (Nat.mem_primeFactors.mpr ⟨hp, hd, hkabs⟩))
      (fun hd => h3 (Nat.mem_primeFactors.mpr ⟨hp, hd, hα0⟩))
      (fun hd => h4 (Nat.mem_primeFactors.mpr ⟨hp, hd, hβ0⟩))
      (fun hd => h5 (Nat.mem_primeFactors.mpr
        ⟨hp, by simpa using Int.natAbs_dvd_natAbs.mpr hd, hdisc0⟩))
    rw [hsp]
    unfold levelPred2
    constructor
    · rintro ⟨-, -, h80, h2, -⟩
      refine ⟨mod_eighty_eq_one_of_dvd265 hp h80, ?_⟩
      rw [div_four_eq_of_mod_sixteen (mod_sixteen_eq_one_of_dvd hp
        (dvd_trans (by norm_num : 16 ∣ 80) h80))]
      exact h2
    · rintro ⟨h80mod, h2⟩
      have hdvd : 80 ∣ p - 1 := dvd_sub_one_of_mod_eq264 (by norm_num) hp.pos h80mod
      refine ⟨hp, dvd_trans (by norm_num : 4 ∣ 80) hdvd, hdvd, ?_, by simp⟩
      rw [div_four_eq_of_mod_sixteen (mod_sixteen_eq_one_of_dvd hp
        (dvd_trans (by norm_num : 16 ∣ 80) hdvd))] at h2
      exact h2

/-- Membership in the split set of `K2MN 4 80 1`, arithmetically, outside `E`. -/
theorem mem_splitPrimesLe_K2MN_four_eighty265 {E : Finset ℕ}
    (hE : ∀ {p : ℕ}, p.Prime → p ∉ E →
      (splitCompletely (K2MN 4 80 1) p ↔ p % 80 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1))
    {p X : ℕ} (hp : p.Prime) (hpE : p ∉ E) :
    p ∈ splitPrimesLe (K2MN 4 80 1) X ↔
      p ≤ X ∧ p % 80 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1 := by
  rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨-, hX⟩, -, hs⟩
    exact ⟨hX, (hE hp hpE).mp hs⟩
  · rintro ⟨hX, h80, h2⟩
    exact ⟨⟨hp.pos, hX⟩, hp, (hE hp hpE).mpr ⟨h80, h2⟩⟩

/-- `p % 80 = 1` implies `p % 16 = 1`. -/
theorem mod_sixteen_of_mod_eighty265 {p : ℕ} (h : p % 80 = 1) : p % 16 = 1 := by
  rw [← Nat.mod_mod_of_dvd p (by norm_num : 16 ∣ 80), h]

/-! ## 3. θ-density limits of the split sets at `n = 80` -/

theorem theta_fcyc_one_eighty265 :
    Tendsto (fun X : ℕ => thetaSplitK (Fcyc2 1 80 1) X / (X : ℝ)) atTop (𝓝 (1 / 32)) := by
  haveI : NumberField (Fcyc2 1 80 1) := numberField_fcyc2 (by norm_num) (by norm_num) 1
  haveI : IsCyclotomicExtension {80} ℚ (Fcyc2 1 80 1) :=
    isCyclotomicExtension_fcyc2 (m := 1) (n := 80) (by norm_num) (by norm_num) 1
  haveI : IsGalois ℚ (Fcyc2 1 80 1) :=
    IsCyclotomicExtension.isGalois {80} ℚ (Fcyc2 1 80 1)
  have h := thetaSplit_div_tendsto_of_PIT (Fcyc2 1 80 1)
    (primeIdealTheoremHyp_all220 (Fcyc2 1 80 1))
  rwa [finrank_fcyc2_one_eighty265] at h

theorem theta_K2MN_four_eighty265 :
    Tendsto (fun X : ℕ => thetaSplitK (K2MN 4 80 1) X / (X : ℝ)) atTop (𝓝 (1 / 64)) := by
  haveI : NumberField (K2MN 4 80 1) :=
    numberField_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  haveI : IsGalois ℚ (K2MN 4 80 1) :=
    isGalois_K2MN (by norm_num) (by norm_num) (by norm_num : (1 : ℤ) ≠ 0)
  have h := thetaSplit_div_tendsto_of_PIT (K2MN 4 80 1)
    (primeIdealTheoremHyp_K2MN_of_idealCounting (by norm_num) (by norm_num)
      (by norm_num : (1 : ℤ) ≠ 0))
  rwa [finrank_K2MN_four_eighty265] at h

/-! ## 4. The modulus-`5` admissible core

The set `{p ≡ 1 (16), p ≢ 1 (5), 2^{p/4} ≠ 1}`: the `M = 3` template identity with
`{p ≡ 2 (3)}` replaced by the weaker but split-expressible `{p ≢ 1 (5)}`
(`p ≡ 1 (16)` and `p ≢ 1 (5)` is the complement of `p ≡ 1 (80)`).  Every prime in
it is admissible for `k = -2^10 = -1024` (§5), so its θ-density `3/64` gives
`MainDivergesFour (-1024)`. -/

/-- The admissible core of the modulus-`5` quartic filter: primes `p ≤ X` with
`p ≡ 1 (16)`, `p ≢ 1 (5)` and `2` not a fourth power mod `p`. -/
noncomputable def quarticSetFive265 (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ p % 16 = 1 ∧ p % 5 ≠ 1 % 5 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1)

theorem mem_quarticSetFive265 {p X : ℕ} :
    p ∈ quarticSetFive265 X ↔
      p ≤ X ∧ p.Prime ∧ p % 16 = 1 ∧ p % 5 ≠ 1 % 5 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1 := by
  rw [quarticSetFive265, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem quarticSetFive265_mono {X Y : ℕ} (hXY : X ≤ Y) :
    quarticSetFive265 X ⊆ quarticSetFive265 Y := by
  intro p hp
  rw [mem_quarticSetFive265] at hp ⊢
  exact ⟨le_trans hp.1 hXY, hp.2⟩

/-- The underlying set of the modulus-`5` admissible core. -/
def quarticCoreFive265 : Set ℕ :=
  {p : ℕ | p.Prime ∧ p % 16 = 1 ∧ p % 5 ≠ 1 % 5 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1}

theorem mem_quarticCoreFive265 {p : ℕ} :
    p ∈ quarticCoreFive265 ↔
      p.Prime ∧ p % 16 = 1 ∧ p % 5 ≠ 1 % 5 ∧ (2 : ZMod p) ^ (p / 4) ≠ 1 := Iff.rfl

/-- Primes `p ≤ X` with `p ≡ 1 (mod 80)`. -/
noncomputable def a80Set265 (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % 80 = 1)

/-- Primes `p ≤ X` with `p ≡ 1 (mod 80)` and `2` a fourth power mod `p`. -/
noncomputable def b80Set265 (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ p % 80 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1)

theorem mem_a80Set265 {p X : ℕ} :
    p ∈ a80Set265 X ↔ p ≤ X ∧ p.Prime ∧ p % 80 = 1 := by
  rw [a80Set265, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem mem_b80Set265 {p X : ℕ} :
    p ∈ b80Set265 X ↔ p ≤ X ∧ p.Prime ∧ p % 80 = 1 ∧ (2 : ZMod p) ^ (p / 4) = 1 := by
  rw [b80Set265, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- `p % 80 = 1` implies `p % 5 = 1`. -/
theorem mod_five_of_mod_eighty265 {p : ℕ} (h : p % 80 = 1) : p % 5 = 1 % 5 := by
  rw [← Nat.mod_mod_of_dvd p (by norm_num : 5 ∣ 80), h]

/-- **Exact arithmetic identity:** the admissible core at `M = 5` is
`{p ≡ 1 (16)}` minus `{p ≡ 1 (80)}` and `{p ≡ 1 (16), 2^{p/4} = 1}`. -/
theorem quarticSetFive265_eq265 (X : ℕ) :
    quarticSetFive265 X = a1Set264 X \ (a80Set265 X ∪ b16Set264 X) := by
  ext p
  rw [mem_quarticSetFive265, Finset.mem_sdiff, Finset.mem_union, mem_a1Set264,
    mem_a80Set265, mem_b16Set264, not_or]
  constructor
  · rintro ⟨hX, hp, h16, h5, hq⟩
    refine ⟨⟨hX, hp, h16⟩, ?_, ?_⟩
    · rintro ⟨-, -, h80⟩
      exact h5 (mod_five_of_mod_eighty265 h80)
    · exact fun hc => hq hc.2.2.2
  · rintro ⟨⟨hX, hp, h16⟩, hna, hnb⟩
    refine ⟨hX, hp, h16, ?_, ?_⟩
    · intro h5
      apply hna
      refine ⟨hX, hp, ?_⟩
      have hm5 : p ≡ 1 [MOD 5] := by
        show p % 5 = 1 % 5
        rw [h5]
      have hm16 : p ≡ 1 [MOD 16] := by
        show p % 16 = 1 % 16
        rw [h16]
      have hm80 : p ≡ 1 [MOD 80] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 5 16)).mp
          ⟨hm5, hm16⟩
      have hdvd : 80 ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).mp hm80.symm
      exact mod_eighty_eq_one_of_dvd265 hp hdvd
    · exact fun hb => hnb ⟨hX, hp, h16, hb⟩

/-- **Exact arithmetic identity:** `{p ≡ 1 (80)} ∩ {p ≡ 1 (16), 2^{p/4} = 1}
= {p ≡ 1 (80), 2^{p/4} = 1}`. -/
theorem a80Set265_inter_b16Set264 (X : ℕ) :
    a80Set265 X ∩ b16Set264 X = b80Set265 X := by
  ext p
  rw [Finset.mem_inter, mem_a80Set265, mem_b16Set264, mem_b80Set265]
  constructor
  · rintro ⟨⟨hX, hp, h80⟩, -, -, -, hb⟩
    exact ⟨hX, hp, h80, hb⟩
  · rintro ⟨hX, hp, h80, hb⟩
    exact ⟨⟨hX, hp, h80⟩, hX, hp, mod_sixteen_of_mod_eighty265 h80, hb⟩

/-- The exact sum identity for the modulus-`5` admissible core. -/
theorem sum_quarticSetFive265 (X : ℕ) :
    ∑ p ∈ quarticSetFive265 X, Real.log p =
      ∑ p ∈ a1Set264 X, Real.log p - ∑ p ∈ a80Set265 X, Real.log p
        - ∑ p ∈ b16Set264 X, Real.log p + ∑ p ∈ b80Set265 X, Real.log p := by
  rw [quarticSetFive265_eq265]
  have hsub : a80Set265 X ∪ b16Set264 X ⊆ a1Set264 X := by
    intro p hp
    rw [Finset.mem_union] at hp
    rw [mem_a1Set264]
    rcases hp with hp | hp
    · rw [mem_a80Set265] at hp
      exact ⟨hp.1, hp.2.1, mod_sixteen_of_mod_eighty265 hp.2.2⟩
    · rw [mem_b16Set264] at hp
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hunion : ∑ p ∈ a80Set265 X ∪ b16Set264 X, Real.log p =
      ∑ p ∈ a80Set265 X, Real.log p + ∑ p ∈ b16Set264 X, Real.log p
        - ∑ p ∈ b80Set265 X, Real.log p := by
    have hdisj : Disjoint (b16Set264 X) (a80Set265 X \ b16Set264 X) := Finset.disjoint_sdiff
    have h1 := Finset.sum_union (f := fun p : ℕ => Real.log p) hdisj
    have hun : b16Set264 X ∪ (a80Set265 X \ b16Set264 X) = a80Set265 X ∪ b16Set264 X := by
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [hun] at h1
    have h2 := Finset.sum_inter_add_sum_sdiff (a80Set265 X) (b16Set264 X)
      (fun p : ℕ => Real.log p)
    rw [a80Set265_inter_b16Set264] at h2
    linarith
  have hsdiff := Finset.sum_sdiff (f := fun p : ℕ => Real.log p) hsub
  linarith

/-- **θ-bookkeeping at `M = 5`.** The log-weighted count of `quarticSetFive265`
differs from `θ_{ℚ(ζ₁₆)} − θ_{ℚ(ζ₈₀)} − θ_{K2MN 4 16 1} + θ_{K2MN 4 80 1}` by a
constant. -/
theorem theta_bookkeeping265 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      |(∑ p ∈ quarticSetFive265 X, Real.log p) -
        (thetaSplitK (Fcyc2 1 16 1) X - thetaSplitK (Fcyc2 1 80 1) X -
          thetaSplitK (K2MN 4 16 1) X + thetaSplitK (K2MN 4 80 1) X)| ≤ C := by
  obtain ⟨E16, h2E16, hE16⟩ := exists_exception_set_K2MN_four_sixteen
  obtain ⟨E80, h2E80, hE80⟩ := exists_exception_set_K2MN_four_eighty265
  refine ⟨4 * ∑ p ∈ E16 ∪ E80 ∪ {2, 5}, Real.log p, ?_, ?_⟩
  · have h := Finset.sum_nonneg (s := E16 ∪ E80 ∪ {2, 5})
      (f := fun p : ℕ => Real.log p) fun p _ => Real.log_natCast_nonneg p
    linarith
  · intro X
    set E : Finset ℕ := E16 ∪ E80 ∪ {2, 5} with hE
    have hsub16 : E16 ⊆ E := by
      rw [hE]
      exact Finset.subset_union_left.trans Finset.subset_union_left
    have hsub80 : E80 ⊆ E := by
      rw [hE]
      exact Finset.subset_union_right.trans Finset.subset_union_left
    have h2E : 2 ∈ E := by rw [hE]; simp
    have h5E : 5 ∈ E := by rw [hE]; simp
    have hA1 : a1Set264 X \ E = splitPrimesLe (Fcyc2 1 16 1) X \ E := by
      ext p
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hp, hpE⟩
        rw [mem_a1Set264] at hp
        obtain ⟨hX, hpp, h16⟩ := hp
        have hp2 : p ≠ 2 := by rintro rfl; exact hpE h2E
        exact ⟨(mem_splitPrimesLe_fcyc_one_sixteen hpp hp2).mpr
          ⟨hX, dvd_sub_one_of_mod_sixteen hpp.pos h16⟩, hpE⟩
      · rintro ⟨hp, hpE⟩
        rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
        obtain ⟨⟨-, hX⟩, hpp, hs⟩ := hp
        have hp2 : p ≠ 2 := by rintro rfl; exact hpE h2E
        have h16 : 16 ∣ p - 1 := (splitCompletely_fcyc_one_sixteen_iff hpp hp2).mp hs
        exact ⟨mem_a1Set264.mpr ⟨hX, hpp, mod_sixteen_eq_one_of_dvd hpp h16⟩, hpE⟩
    have hnotDvd80 : ∀ {p : ℕ}, p.Prime → p ∉ E → ¬ p ∣ 80 := by
      intro p hpp hpE
      intro hd
      rw [show (80 : ℕ) = 2 ^ 4 * 5 by norm_num] at hd
      rcases hpp.dvd_mul.mp hd with h | h
      · have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow h
        have hle := Nat.le_of_dvd (by norm_num) h2
        have hp2 : p ≠ 2 := by rintro rfl; exact hpE h2E
        have := hpp.two_le
        omega
      · have hle := Nat.le_of_dvd (by norm_num) h
        have hp5 : p ≠ 5 := by rintro rfl; exact hpE h5E
        exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_five).mp h)
    have hA80 : a80Set265 X \ E = splitPrimesLe (Fcyc2 1 80 1) X \ E := by
      ext p
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hp, hpE⟩
        rw [mem_a80Set265] at hp
        obtain ⟨hX, hpp, h80⟩ := hp
        exact ⟨(mem_splitPrimesLe_fcyc_one_eighty265 hpp (hnotDvd80 hpp hpE)).mpr
          ⟨hX, dvd_sub_one_of_mod_eq264 (by norm_num) hpp.pos h80⟩, hpE⟩
      · rintro ⟨hp, hpE⟩
        rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
        obtain ⟨⟨-, hX⟩, hpp, hs⟩ := hp
        have h80 : 80 ∣ p - 1 :=
          (splitCompletely_fcyc_one_eighty265 hpp (hnotDvd80 hpp hpE)).mp hs
        exact ⟨mem_a80Set265.mpr ⟨hX, hpp, mod_eighty_eq_one_of_dvd265 hpp h80⟩, hpE⟩
    have hB16 : b16Set264 X \ E = splitPrimesLe (K2MN 4 16 1) X \ E := by
      ext p
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hp, hpE⟩
        rw [mem_b16Set264] at hp
        obtain ⟨hX, hpp, h16, h2⟩ := hp
        exact ⟨(mem_splitPrimesLe_K2MN_four_sixteen (E := E16) hE16 hpp
          (fun h => hpE (hsub16 h))).mpr ⟨hX, h16, h2⟩, hpE⟩
      · rintro ⟨hp, hpE⟩
        rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
        obtain ⟨⟨-, hX⟩, hpp, hs⟩ := hp
        obtain ⟨h16, h2⟩ := (hE16 hpp (fun h => hpE (hsub16 h))).mp hs
        exact ⟨mem_b16Set264.mpr ⟨hX, hpp, h16, h2⟩, hpE⟩
    have hB80 : b80Set265 X \ E = splitPrimesLe (K2MN 4 80 1) X \ E := by
      ext p
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hp, hpE⟩
        rw [mem_b80Set265] at hp
        obtain ⟨hX, hpp, h80, h2⟩ := hp
        exact ⟨(mem_splitPrimesLe_K2MN_four_eighty265 (E := E80) hE80 hpp
          (fun h => hpE (hsub80 h))).mpr ⟨hX, h80, h2⟩, hpE⟩
      · rintro ⟨hp, hpE⟩
        rw [splitPrimesLe, Finset.mem_filter, Finset.mem_Ioc] at hp
        obtain ⟨⟨-, hX⟩, hpp, hs⟩ := hp
        obtain ⟨h80, h2⟩ := (hE80 hpp (fun h => hpE (hsub80 h))).mp hs
        exact ⟨mem_b80Set265.mpr ⟨hX, hpp, h80, h2⟩, hpE⟩
    have h1 := abs_sum_sub_le_of_eq_sdiff264 (s := a1Set264 X)
      (t := splitPrimesLe (Fcyc2 1 16 1) X) (E := E) hA1
    have h2 := abs_sum_sub_le_of_eq_sdiff264 (s := a80Set265 X)
      (t := splitPrimesLe (Fcyc2 1 80 1) X) (E := E) hA80
    have h3 := abs_sum_sub_le_of_eq_sdiff264 (s := b16Set264 X)
      (t := splitPrimesLe (K2MN 4 16 1) X) (E := E) hB16
    have h4 := abs_sum_sub_le_of_eq_sdiff264 (s := b80Set265 X)
      (t := splitPrimesLe (K2MN 4 80 1) X) (E := E) hB80
    rw [sum_quarticSetFive265]
    unfold thetaSplitK
    refine le_trans (abs_four_sub_four_le264
      (C := ∑ p ∈ E, Real.log p) ?_ ?_ ?_ ?_) (le_of_eq (by ring))
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- `θ`-density of the modulus-`5` admissible core:
`θ(x)/x → 1/8 - 1/32 - 1/16 + 1/64 = 3/64`. -/
theorem theta_quarticFive265_div_tendsto :
    Tendsto (fun X : ℕ => (∑ p ∈ quarticSetFive265 X, Real.log p) / (X : ℝ))
      atTop (𝓝 (3 / 64)) := by
  obtain ⟨C, hC, hbook⟩ := theta_bookkeeping265
  have h1 := theta_fcyc_one_sixteen264
  have h2 := theta_fcyc_one_eighty265
  have h3 := theta_K2MN_four_sixteen264
  have h4 := theta_K2MN_four_eighty265
  have hdiff : Tendsto (fun X : ℕ =>
      (thetaSplitK (Fcyc2 1 16 1) X - thetaSplitK (Fcyc2 1 80 1) X -
        thetaSplitK (K2MN 4 16 1) X + thetaSplitK (K2MN 4 80 1) X) / (X : ℝ))
      atTop (𝓝 (3 / 64)) := by
    have h := ((h1.sub h2).sub h3).add h4
    have hval : (1 : ℝ) / 8 - 1 / 32 - 1 / 16 + 1 / 64 = 3 / 64 := by norm_num
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards with X
    rw [add_div, sub_div, sub_div]
  have herr : Tendsto (fun X : ℕ => ((∑ p ∈ quarticSetFive265 X, Real.log p) -
      (thetaSplitK (Fcyc2 1 16 1) X - thetaSplitK (Fcyc2 1 80 1) X -
        thetaSplitK (K2MN 4 16 1) X + thetaSplitK (K2MN 4 80 1) X)) / (X : ℝ))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun X : ℕ => C / (X : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    refine squeeze_zero_norm (a := fun X : ℕ => C / (X : ℝ)) ?_ hlim
    intro X
    rcases Nat.eq_zero_or_pos X with hX | hX
    · subst hX
      simp
    · have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hX0]
      exact div_le_div_of_nonneg_right (abs_le.mpr (abs_le.mp (hbook X))) hX0.le
  have hsum := hdiff.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hX0 : (X : ℝ) ≠ 0 := by
    have : X ≠ 0 := by omega
    exact_mod_cast this
  rw [← add_div]
  congr 1
  ring

/-- **Eventual linear bounds** for the modulus-`5` admissible core, from its
density limit `3/64`: for `c < 3/64 < C`, eventually `c·X ≤ θ X ≤ C·X`. -/
theorem theta_bounds265 {c C : ℝ} (hc : c < 3 / 64) (hC : 3 / 64 < C) :
    ∀ᶠ X : ℕ in atTop,
      c * X ≤ ∑ p ∈ quarticSetFive265 X, Real.log p ∧
      ∑ p ∈ quarticSetFive265 X, Real.log p ≤ C * X := by
  have hmem : ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ quarticSetFive265 X, Real.log p) / (X : ℝ) ∈ Set.Ioo c C :=
    theta_quarticFive265_div_tendsto.eventually (isOpen_Ioo.mem_nhds ⟨hc, hC⟩)
  filter_upwards [hmem, eventually_ge_atTop 1] with X hX hX1
  rw [Set.mem_Ioo] at hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  exact ⟨le_of_lt ((lt_div_iff₀ hX0).mp hX.1), le_of_lt ((div_lt_iff₀ hX0).mp hX.2)⟩

/-- **Geometric-block divergence for `quarticSetFive265`** (the Phase 262/264 block
lemma with the `3/64`-density set; parameters `c, C` free with `C < 2c`). -/
theorem tendsto_quarticRecip265_atTop {c C : ℝ} (hc : 0 < c) (hCc : C < 2 * c)
    (hbound : ∀ᶠ X : ℕ in atTop,
      c * X ≤ ∑ p ∈ quarticSetFive265 X, Real.log p ∧
      ∑ p ∈ quarticSetFive265 X, Real.log p ≤ C * X) :
    Tendsto (fun X : ℕ => ∑ p ∈ quarticSetFive265 X, (1 : ℝ) / p) atTop atTop := by
  have hδ : 0 < 2 * c - C := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hbound
  obtain ⟨N0, hN0⟩ : ∃ N0, X0 ≤ 2 ^ N0 := ⟨X0, le_of_lt X0.lt_two_pow_self⟩
  set H : ℝ := ∑ j ∈ Finset.range N0, 1 / ((j : ℝ) + 1) with hH
  have hmono : Monotone fun X : ℕ => ∑ p ∈ quarticSetFive265 X, (1 : ℝ) / p := by
    intro X Y hXY
    exact Finset.sum_le_sum_of_subset_of_nonneg (quarticSetFive265_mono hXY)
      (fun p _ _ => by positivity)
  refine tendsto_atTop_atTop_of_monotone hmono (fun b => ?_)
  have hlogN : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨N, hbN, hNN0⟩ := ((hlogN.eventually (eventually_ge_atTop
    (b * (2 * Real.log 2) / (2 * c - C) + H + 1))).and
      (eventually_ge_atTop N0)).exists
  refine ⟨2 ^ N, ?_⟩
  have hstep : ∀ j : ℕ,
      (∑ p ∈ quarticSetFive265 (2 ^ (j + 1)) \ quarticSetFive265 (2 ^ j), (1 : ℝ) / p) =
      (∑ p ∈ quarticSetFive265 (2 ^ (j + 1)), (1 : ℝ) / p) -
      (∑ p ∈ quarticSetFive265 (2 ^ j), (1 : ℝ) / p) := by
    intro j
    have hsub : quarticSetFive265 (2 ^ j) ⊆ quarticSetFive265 (2 ^ (j + 1)) :=
      quarticSetFive265_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have h := Finset.sum_sdiff (f := fun p : ℕ => (1 : ℝ) / p) hsub
    linarith
  have htel : ∑ j ∈ Finset.Ico N0 N,
      (∑ p ∈ quarticSetFive265 (2 ^ (j + 1)) \ quarticSetFive265 (2 ^ j), (1 : ℝ) / p) =
      ∑ p ∈ quarticSetFive265 (2 ^ N), (1 : ℝ) / p -
        ∑ p ∈ quarticSetFive265 (2 ^ N0), (1 : ℝ) / p := by
    rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_Ico_eq_sub _ hNN0]
    have h1 : ∑ k ∈ Finset.range N,
        ((∑ p ∈ quarticSetFive265 (2 ^ (k + 1)), (1 : ℝ) / p) -
        (∑ p ∈ quarticSetFive265 (2 ^ k), (1 : ℝ) / p)) =
        ∑ p ∈ quarticSetFive265 (2 ^ N), (1 : ℝ) / p -
          ∑ p ∈ quarticSetFive265 (2 ^ 0), (1 : ℝ) / p :=
      Finset.sum_range_sub (fun k : ℕ => ∑ p ∈ quarticSetFive265 (2 ^ k), (1 : ℝ) / p) N
    have h0 : ∑ k ∈ Finset.range N0,
        ((∑ p ∈ quarticSetFive265 (2 ^ (k + 1)), (1 : ℝ) / p) -
        (∑ p ∈ quarticSetFive265 (2 ^ k), (1 : ℝ) / p)) =
        ∑ p ∈ quarticSetFive265 (2 ^ N0), (1 : ℝ) / p -
          ∑ p ∈ quarticSetFive265 (2 ^ 0), (1 : ℝ) / p :=
      Finset.sum_range_sub (fun k : ℕ => ∑ p ∈ quarticSetFive265 (2 ^ k), (1 : ℝ) / p) N0
    linarith [h1, h0]
  have hper : ∀ j ∈ Finset.Ico N0 N,
      (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
        ∑ p ∈ quarticSetFive265 (2 ^ (j + 1)) \ quarticSetFive265 (2 ^ j), (1 : ℝ) / p := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨hjN0, -⟩ := hj
    have hj0 : X0 ≤ 2 ^ j := le_trans hN0 (Nat.pow_le_pow_right (by norm_num) hjN0)
    have hsub : quarticSetFive265 (2 ^ j) ⊆ quarticSetFive265 (2 ^ (j + 1)) :=
      quarticSetFive265_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have hθ : (2 * c - C) * (2 : ℝ) ^ j ≤
        ∑ p ∈ quarticSetFive265 (2 ^ (j + 1)) \ quarticSetFive265 (2 ^ j), Real.log p := by
      have h1 : c * ((2 ^ (j + 1) : ℕ) : ℝ) ≤
          ∑ p ∈ quarticSetFive265 (2 ^ (j + 1)), Real.log p :=
        (hX0 _ (le_trans hj0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))).1
      have h2 : ∑ p ∈ quarticSetFive265 (2 ^ j), Real.log p ≤ C * ((2 ^ j : ℕ) : ℝ) :=
        (hX0 _ hj0).2
      have hcast1 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by
        rw [pow_succ]
        push_cast
        ring
      have hcast2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by
        push_cast
        ring
      rw [hcast1] at h1
      rw [hcast2] at h2
      have hsum := Finset.sum_sdiff (f := fun p : ℕ => Real.log p) hsub
      linarith
    have hK : (0 : ℝ) < ((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1) := by positivity
    have hterm : ∀ p ∈ quarticSetFive265 (2 ^ (j + 1)) \ quarticSetFive265 (2 ^ j),
        Real.log p / (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) ≤ (1 : ℝ) / p := by
      intro p hp
      obtain ⟨hp1, -⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpX, hpp, -, -, -⟩ := mem_quarticSetFive265.mp hp1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hcast : ((2 : ℕ) ^ (j + 1) : ℝ) = (2 : ℝ) ^ (j + 1) := by
        push_cast
        ring
      have hpX' : (p : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        rw [← hcast]
        exact_mod_cast hpX
      have hlogp : Real.log p ≤ ((j : ℝ) + 1) * Real.log 2 := by
        have h := Real.log_le_log hp0 hpX'
        rw [Real.log_pow] at h
        push_cast at h
        exact h
      have hinv : (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 / p := by
        rw [one_div, one_div]
        exact inv_anti₀ hp0 hpX'
      have hAB : ((j : ℝ) + 1) * Real.log 2 ≠ 0 := by positivity
      have hC2 : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      calc Real.log p / (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1))
          = Real.log p / (((j : ℝ) + 1) * Real.log 2) * (1 / (2 : ℝ) ^ (j + 1)) := by
            field_simp
        _ ≤ 1 * (1 / (2 : ℝ) ^ (j + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]
            exact hlogp
        _ ≤ 1 / p := by simpa using hinv
    have hsum : (∑ p ∈ quarticSetFive265 (2 ^ (j + 1)) \ quarticSetFive265 (2 ^ j),
          Real.log p) /
          (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) ≤
        ∑ p ∈ quarticSetFive265 (2 ^ (j + 1)) \ quarticSetFive265 (2 ^ j), (1 : ℝ) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hterm
    have hkey : (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) =
        (2 * c - C) * (2 : ℝ) ^ j /
          (((j : ℝ) + 1) * Real.log 2 * (2 : ℝ) ^ (j + 1)) := by
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hl2 : Real.log 2 ≠ 0 := hlog2.ne'
      rw [pow_succ]
      field_simp
    rw [hkey]
    exact le_trans (div_le_div_of_nonneg_right hθ hK.le) hsum
  have hharm : Real.log ((N : ℝ) + 1) - H ≤
      ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) :=
      log_succ_le_sum_range_inv262 N
    have h2 : ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) =
        ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) - H := by
      rw [hH]
      exact Finset.sum_Ico_eq_sub _ hNN0
    linarith
  have hblock : ∑ j ∈ Finset.Ico N0 N,
      (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
      ∑ p ∈ quarticSetFive265 (2 ^ N), (1 : ℝ) / p := by
    have hnonneg : (0 : ℝ) ≤ ∑ p ∈ quarticSetFive265 (2 ^ N0), (1 : ℝ) / p :=
      Finset.sum_nonneg fun p _ => by positivity
    have h1 : ∑ j ∈ Finset.Ico N0 N,
        (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) ≤
        ∑ j ∈ Finset.Ico N0 N,
          (∑ p ∈ quarticSetFive265 (2 ^ (j + 1)) \ quarticSetFive265 (2 ^ j), (1 : ℝ) / p) :=
      Finset.sum_le_sum hper
    rw [htel] at h1
    linarith
  have hcomb : (2 * c - C) / (2 * Real.log 2) * (Real.log ((N : ℝ) + 1) - H) ≤
      ∑ j ∈ Finset.Ico N0 N, (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) := by
    have hcoef : (0 : ℝ) ≤ (2 * c - C) / (2 * Real.log 2) :=
      div_nonneg hδ.le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hharm hcoef
    have hsum : (2 * c - C) / (2 * Real.log 2) *
        ∑ j ∈ Finset.Ico N0 N, 1 / ((j : ℝ) + 1) =
        ∑ j ∈ Finset.Ico N0 N, (2 * c - C) / (2 * ((j : ℝ) + 1) * Real.log 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hl2 : Real.log 2 ≠ 0 := hlog2.ne'
      field_simp
    linarith [hmul, hsum]
  have hfinal : b ≤ (2 * c - C) / (2 * Real.log 2) * (Real.log ((N : ℝ) + 1) - H) := by
    have hcoef : (0 : ℝ) ≤ (2 * c - C) / (2 * Real.log 2) :=
      div_nonneg hδ.le (by linarith)
    have hmul : (2 * c - C) / (2 * Real.log 2) *
        (b * (2 * Real.log 2) / (2 * c - C) + 1) ≤
        (2 * c - C) / (2 * Real.log 2) * (Real.log ((N : ℝ) + 1) - H) := by
      refine mul_le_mul_of_nonneg_left ?_ hcoef
      linarith
    have heq : (2 * c - C) / (2 * Real.log 2) *
        (b * (2 * Real.log 2) / (2 * c - C) + 1) =
        b + (2 * c - C) / (2 * Real.log 2) := by
      have hδne : 2 * c - C ≠ 0 := hδ.ne'
      have hl2 : 2 * Real.log 2 ≠ 0 := by positivity
      field_simp
    linarith [hmul, heq, hcoef]
  linarith [hfinal, hcomb, hblock]

/-! ## 5. Admissibility at `k = -2^10 = -1024` from `p ≢ 1 (5)`

The Phase 259 admissibility proof (`admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_modEq`)
uses `p ≡ 2 (mod oddPartN i)` only to kill odd primes `ℓ ∣ gcd u (2i'+1)`: it needs
`p ≢ 1 (mod ℓ)` for `ℓ ∣ oddPartN i`.  The variant below assumes exactly that,
which `{p ≢ 1 (5)}` provides at `i = 10` (`oddPartN 10 = 5`). -/

/-- If `x % ℓ ≠ 1 % ℓ` (`x > 0`, `ℓ` prime) then `ℓ ∤ x - 1`. -/
theorem not_dvd_sub_one_of_mod_ne_one265 {x ℓ : ℕ} (hℓ : ℓ.Prime) (hx : 0 < x)
    (hxi : x % ℓ ≠ 1 % ℓ) : ¬ ℓ ∣ x - 1 := by
  intro h
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  have h1 : (x - 1) % ℓ = 0 := Nat.mod_eq_zero_of_dvd h
  have hxeq : x = (x - 1) + 1 := by omega
  have hxmod : x % ℓ = 1 % ℓ := by
    rw [hxeq, Nat.add_mod, h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < ℓ),
      Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
  exact hxi hxmod

/-- **Admissibility at `k = -2^i`, `i ≡ 2 (mod 4)`, from `p ≢ 1 (mod ℓ)` for every
prime `ℓ ∣ oddPartN i`.**  The Phase 259 §4 proof with the odd-part kill supplied
by `not_dvd_sub_one_of_mod_ne_one265`. -/
theorem admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_forall_mod_ne_one265 {i p : ℕ}
    (hi : i % 4 = 2) (hp : p.Prime) (h16 : p % 16 = 1)
    (h4 : (2 : ZMod p) ^ (p / 4) ≠ 1)
    (hpi : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ oddPartN i → p % ℓ ≠ 1 % ℓ) :
    p ∈ admissibleFourPrimes (-((2 : ℤ) ^ i)) := by
  have hp17 : 17 ≤ p := by
    have := hp.two_le
    omega
  have hp2 : 2 < p := by omega
  have hi0 : i ≠ 0 := by omega
  refine ⟨hp, hp2, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hZ : (p : ℤ) ∣ (2 : ℤ) ^ i := dvd_neg.mp ⟨c, hc⟩
    have hnat : p ∣ 2 ^ i := by
      have hZ' : (p : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by
        push_cast
        exact hZ
      exact Int.natCast_dvd_natCast.mp hZ'
    have h2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hnat
    have hle := Nat.le_of_dvd (by norm_num) h2dvd
    omega
  · haveI : Fact p.Prime := ⟨hp⟩
    have hp2' : p ≠ 2 := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hneg : (2 : ZMod p) ^ (p / 4) = -1 :=
      pow_four_eq_neg_one_of_ne_one hp h16 h4
    have h8t : 8 ∣ orderOf (2 : ZMod p) :=
      eight_dvd_orderOf_two_of_pow_four_eq_neg_one hp h16 hneg
    have h2t : 2 ∣ orderOf (2 : ZMod p) := dvd_trans (by norm_num : 2 ∣ 8) h8t
    have hte : Even (orderOf (2 : ZMod p)) := even_iff_two_dvd.mpr h2t
    have hnegHalf : (2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2) = -1 :=
      two_pow_half_orderOf_eq_neg_one hp hp2' hte
    obtain ⟨u, hu⟩ := h8t
    have ht2u : orderOf (2 : ZMod p) / 2 = 4 * u := by
      rw [hu]
      omega
    obtain ⟨i', hi'⟩ : ∃ i', i = 4 * i' + 2 := ⟨i / 4, by omega⟩
    have hoddv : Odd (2 * i' + 1) := ⟨i', by ring⟩
    -- Odd part of `gcd u (2i'+1)`: killed by `p ≢ 1 (mod ℓ)`.
    have hguv : Nat.gcd u (2 * i' + 1) = 1 := by
      by_contra hne
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
      have hℓu : ℓ ∣ u := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
      have hℓv : ℓ ∣ 2 * i' + 1 := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        obtain ⟨c, hc⟩ := hℓv
        omega
      have hℓi : ℓ ∣ i := by
        have hmul : ℓ ∣ 2 * (2 * i' + 1) := dvd_mul_of_dvd_right hℓv 2
        have heq : 2 * (2 * i' + 1) = 4 * i' + 2 := by ring
        rw [hi']
        rwa [heq] at hmul
      have hℓm : ℓ ∣ oddPartN i := dvd_oddPartN_of_dvd hℓ hℓ2 hℓi
      have hℓt : ℓ ∣ orderOf (2 : ZMod p) := by
        rw [hu]
        exact dvd_mul_of_dvd_right hℓu 8
      exact not_dvd_sub_one_of_mod_ne_one265 hℓ (by omega : 0 < p) (hpi ℓ hℓ hℓm)
        (dvd_trans hℓt horddvd)
    -- Remove the factor `2` in front of `u`.
    have hgu2v : Nat.gcd (2 * u) (2 * i' + 1) = 1 := by
      refine Nat.dvd_antisymm ?_ ?_
      · have hgv : Nat.gcd (2 * u) (2 * i' + 1) ∣ 2 * i' + 1 :=
          Nat.gcd_dvd_right _ _
        have hgodd : Odd (Nat.gcd (2 * u) (2 * i' + 1)) := Odd.of_dvd_nat hoddv hgv
        have hcop : Nat.Coprime (Nat.gcd (2 * u) (2 * i' + 1)) 2 :=
          hgodd.coprime_two_right
        have hgu : Nat.gcd (2 * u) (2 * i' + 1) ∣ u :=
          hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
        have hgg : Nat.gcd (2 * u) (2 * i' + 1) ∣ Nat.gcd u (2 * i' + 1) :=
          Nat.dvd_gcd hgu hgv
        rwa [hguv] at hgg
      · exact one_dvd _
    -- `gcd t (2i) = 4`
    have hgt2i : Nat.gcd (orderOf (2 : ZMod p)) (2 * i) = 4 := by
      have ht_eq : orderOf (2 : ZMod p) = 4 * (2 * u) := by rw [hu]; ring
      have h2i_eq : 2 * i = 4 * (2 * i' + 1) := by rw [hi']; ring
      rw [ht_eq, h2i_eq, Nat.gcd_mul_left, hgu2v, mul_one]
    -- Two-part: `gcd t (i + t/2)` is even, divides `4`, and is not divisible by `4`.
    have h2g : 2 ∣ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) := by
      refine Nat.dvd_gcd h2t ?_
      have hie : i + orderOf (2 : ZMod p) / 2 = 2 * (2 * i' + 1 + 2 * u) := by
        rw [hi', ht2u]
        ring
      rw [hie]
      exact dvd_mul_right 2 _
    have h4g : ¬ 4 ∣ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) := by
      intro h4gd
      have h4e : 4 ∣ i + orderOf (2 : ZMod p) / 2 := dvd_trans h4gd (Nat.gcd_dvd_right _ _)
      have hmod : (i + orderOf (2 : ZMod p) / 2) % 4 = 2 := by
        rw [hi', ht2u]
        omega
      have h0 : (i + orderOf (2 : ZMod p) / 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4e
      omega
    have hg4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 4 := by
      have hgt : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          orderOf (2 : ZMod p) := Nat.gcd_dvd_left _ _
      have hges : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          i + orderOf (2 : ZMod p) / 2 := Nat.gcd_dvd_right _ _
      have hg2e : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          2 * (i + orderOf (2 : ZMod p) / 2) := dvd_mul_of_dvd_right hges 2
      have hsub := Nat.dvd_sub hg2e hgt
      have h2i : 2 * (i + orderOf (2 : ZMod p) / 2) - orderOf (2 : ZMod p) = 2 * i := by
        rw [hu]
        omega
      have hg2i : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 2 * i := by
        rwa [h2i] at hsub
      have hgg : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          Nat.gcd (orderOf (2 : ZMod p)) (2 * i) := Nat.dvd_gcd hgt hg2i
      rwa [hgt2i] at hgg
    have hgcd : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) = 2 := by
      have hle4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≤ 4 :=
        Nat.le_of_dvd (by norm_num) hg4
      have hge2 : 2 ≤ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) :=
        Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hg4 (by norm_num)) h2g
      have hne4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≠ 4 :=
        fun heq => h4g (by rw [heq])
      have hne3 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≠ 3 := by
        intro h3
        have h34 : 3 ∣ 4 := h3 ▸ hg4
        norm_num at h34
      omega
    -- Cast `-2^i` as `2^(i + t/2)` and compare orders.
    have hcast : ((-((2 : ℤ) ^ i) : ℤ) : ZMod p) =
        (2 : ZMod p) ^ (i + orderOf (2 : ZMod p) / 2) := by
      push_cast
      rw [show -((2 : ZMod p) ^ i) = (-1) * (2 : ZMod p) ^ i by ring, ← hnegHalf, ← pow_add]
      congr 1
      omega
    have h4ord : orderOf (4 : ZMod p) = orderOf (2 : ZMod p) / 2 := by
      have h4eq : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by ring
      rw [h4eq, orderOf_pow' (x := (2 : ZMod p)) (n := 2) (by norm_num)]
      rw [Nat.gcd_eq_right h2t]
    rw [hcast, orderOf_pow' (x := (2 : ZMod p))
      (by omega : i + orderOf (2 : ZMod p) / 2 ≠ 0), hgcd, h4ord]

/-- `oddPartN 10 = 5`. -/
theorem oddPartN_ten265 : oddPartN 10 = 5 := by
  have h := oddPartN_two_mul_odd264 (m := 5) ⟨2, by norm_num⟩
  simpa using h

/-- The `M = 3` trick (`2 ≡ -1`) fails at `M = 5`: `2` has order `4` in `(ℤ/5)ˣ`. -/
theorem two_mod_five_ne_neg_one265 : 2 % 5 ≠ (5 - 1) % 5 := by norm_num

/-- **Admissibility at `k = -1024 = -2^10`** from `p ≡ 1 (16)`, `2^{p/4} ≠ 1` and
`p ≢ 1 (5)` (the `M = 5` core). -/
theorem admissibleFourPrimes_neg_pow265 {p : ℕ} (hp : p.Prime) (h16 : p % 16 = 1)
    (h4 : (2 : ZMod p) ^ (p / 4) ≠ 1) (h5 : p % 5 ≠ 1 % 5) :
    p ∈ admissibleFourPrimes (-1024) := by
  have h := admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_forall_mod_ne_one265
    (i := 10) (p := p) (by norm_num) hp h16 h4 ?_
  · rwa [show -((2 : ℤ) ^ 10) = -1024 by norm_num] at h
  · intro ℓ hℓ hℓdvd
    rw [oddPartN_ten265] at hℓdvd
    rw [(Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_five).mp hℓdvd]
    exact h5

/-- `AdmRecipDivergesFour (-1024)`: the admissible-set reciprocal sum diverges,
from the `3/64`-density of the modulus-`5` core. -/
theorem admRecipDivergesFour_neg_pow265 : AdmRecipDivergesFour (-1024) := by
  have hdiv : Tendsto (fun X : ℕ => ∑ p ∈ (Finset.range (X + 1)).filter
      (fun p => p ∈ quarticCoreFive265), (1 : ℝ) / p) atTop atTop := by
    have h := tendsto_quarticRecip265_atTop (c := 5 / 128) (C := 7 / 128)
      (by norm_num) (by norm_num) (theta_bounds265 (by norm_num) (by norm_num))
    simpa [quarticCoreFive265, quarticSetFive265] using h
  exact tendsto_sum_filter_of_subset (T := quarticCoreFive265) hdiv
    (fun p hp => admissibleFourPrimes_neg_pow265 hp.1 hp.2.1 hp.2.2.2 hp.2.2.1)

/-- **`MainDivergesFour (-1024)`**, unconditional: the `i = 10` member of the
`i ≡ 2 (mod 4)` family (`oddPartN 10 = 5`), via the admissible-core density.
`-1024 = -2^10 = -4^5`. -/
theorem mainDivergesFour_neg_pow265 : MainDivergesFour (-1024) :=
  mainDivergesFour_of_ppowHyp_admRecip257
    (by simpa using PPowHyp219_neg_two_pow (i := 10)) admRecipDivergesFour_neg_pow265

end ProofGen.Erdos479
