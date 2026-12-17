module

public import ProofGen.Erdos479.Phase64Descent

/-!
# Erdős Problem 479: Phase 65 — Pairing Assembly (Prime Case)

`[F⟮α,β⟯:F] ∈ {1, q, q²}` for `α^q = a₁`, `β^q = a₂` (`q` prime,
`ζq ∈ F`), by the dependence pattern: both powers ⟹ `1`;
dependence or a single power ⟹ `q`; independence ⟹ `q²`.
Inputs: Lemma D1 orders (Phase 61), descent (Phase 64), symmetry
of dependence. The `q²` case carries independence in both
directions. Odd-part evaluation over `Fcyc` and the 2-part remain.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- Symmetry of dependence: `a₁ = c^q·a₂^i` either makes `a₁` a
`q`-th power or gives dependence the other way. -/
theorem depends_symm {F : Type*} [Field F] {q : ℕ} (hq : q.Prime)
    {a1 a2 : F} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (h : ∃ i : ℕ, i < q ∧ ∃ c : F, a1 = c ^ q * a2 ^ i) :
    (∃ x : F, x ^ q = a1) ∨ (∃ j : ℕ, j < q ∧ ∃ c : F, a2 = c ^ q * a1 ^ j) := by
  obtain ⟨i, hiq, c, hc⟩ := h
  by_cases hi0 : i = 0
  · left
    refine ⟨c, ?_⟩
    rw [hi0, pow_zero, mul_one] at hc
    exact hc.symm
  · right
    have hcop : Nat.Coprime i q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hdvd => by
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd
      omega)).symm
    -- inverse of `i` mod `q`
    obtain ⟨j, hjq, hmod⟩ : ∃ j : ℕ, j < q ∧ i * j ≡ 1 [MOD q] := by
      haveI : NeZero q := ⟨hq.pos.ne'⟩
      refine ⟨ZMod.val (((ZMod.unitOfCoprime i hcop)⁻¹ : (ZMod q)ˣ) : ZMod q),
        ZMod.val_lt _, ?_⟩
      have h1 : (i : ZMod q) *
          (ZMod.val (((ZMod.unitOfCoprime i hcop)⁻¹ : (ZMod q)ˣ) : ZMod q) : ZMod q) = 1 := by
        rw [show ((ZMod.val (((ZMod.unitOfCoprime i hcop)⁻¹ : (ZMod q)ˣ) : ZMod q) : ℕ) :
            ZMod q) = (((ZMod.unitOfCoprime i hcop)⁻¹ : (ZMod q)ˣ) : ZMod q) from
          (ZMod.natCast_val _).trans (ZMod.cast_id q _)]
        have h2 := congrArg Units.val (inv_mul_cancel (ZMod.unitOfCoprime i hcop))
        simp only [Units.val_mul, Units.val_one] at h2
        rw [ZMod.coe_unitOfCoprime] at h2
        rw [mul_comm] at h2
        exact h2
      apply (ZMod.natCast_eq_natCast_iff _ 1 q).mp
      rw [Nat.cast_mul, Nat.cast_one]
      exact h1
    have hjpos : 0 < j := by
      by_contra hj0
      have hj0' : j = 0 := by omega
      rw [hj0', mul_zero] at hmod
      have hdvd1 : q ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmod.symm
      have hle := Nat.le_of_dvd one_pos hdvd1
      have hq2 : 2 ≤ q := hq.two_le
      omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, i * j = q * k + 1 := by
      have h5 : q ∣ i * j - 1 :=
        (Nat.modEq_iff_dvd' (Nat.mul_pos (Nat.pos_of_ne_zero hi0) hjpos)).mp hmod.symm
      obtain ⟨k, hk⟩ := h5
      refine ⟨k, ?_⟩
      have hij1 : 1 ≤ i * j := Nat.mul_pos (Nat.pos_of_ne_zero hi0) hjpos
      omega
    have hc0 : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_pow hq.pos.ne', zero_mul] at hc
      exact ha1 hc
    refine ⟨j, hjq, c⁻¹ ^ j * (a2 ^ k)⁻¹, ?_⟩
    have h1 : a2 ^ (i * j) = (a1 / c ^ q) ^ j := by
      rw [pow_mul]
      have h2 : a2 ^ i = a1 / c ^ q := by
        rw [eq_div_iff (pow_ne_zero q hc0), mul_comm]
        exact hc.symm
      rw [h2]
    have h2 : a2 ^ (i * j) = a2 * (a2 ^ q) ^ k := by
      rw [hk, pow_add, pow_mul, pow_one]
      ring
    have h3 : a2 = (a1 / c ^ q) ^ j / (a2 ^ q) ^ k := by
      rw [← h1, h2]
      field_simp
    calc a2 = (a1 / c ^ q) ^ j / (a2 ^ q) ^ k := h3
      _ = (c⁻¹ ^ j * (a2 ^ k)⁻¹) ^ q * a1 ^ j := by
          rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← pow_mul, inv_pow,
            ← pow_mul, inv_pow, ← pow_mul, mul_comm q j, inv_pow, ← pow_mul,
            mul_comm k q]
          ring

/-- Order helper: `[F⟮α⟯:F] ∈ {1, q}` for `α^q = a`, `q` prime. -/
theorem finrank_adjoin_prime_pow_order {F E : Type*} [Field F] [Field E]
    [Algebra F E] {q : ℕ} (hq : q.Prime) {a : F} (ha : a ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η q)
    {α : E} (hαint : IsIntegral F α) (hαN : α ^ q = algebraMap F E a) :
    Module.finrank F (IntermediateField.adjoin F {α}) =
      if ∃ x : F, x ^ q = a then 1 else q := by
  classical
  rw [finrank_adjoin_radical hαint hαN hq.pos ha η hη]
  set d := sInf {t : ℕ | 0 < t ∧ ∃ x : F, x ^ q = a ^ t} with hddef
  have hq_mem : q ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ q = a ^ t} := ⟨hq.pos, a, rfl⟩
  have hdmem : d ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ q = a ^ t} :=
    Nat.sInf_mem ⟨q, hq_mem⟩
  have hdvdq : d ∣ q := by
    by_contra hdvdq
    obtain ⟨hdpos, b, hb⟩ := hdmem
    have hb0 : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_pow hq.pos.ne'] at hb
      exact pow_ne_zero d ha hb.symm
    have hrpos : 0 < q % d := by
      by_contra hcon
      have hzz : q % d = 0 := by omega
      exact hdvdq (Nat.dvd_of_mod_eq_zero hzz)
    have hpow : (a / b ^ (q / d)) ^ q = a ^ (q % d) := by
      have hdecomp : q = d * (q / d) + q % d := (Nat.div_add_mod q d).symm
      calc (a / b ^ (q / d)) ^ q = a ^ q / (b ^ q) ^ (q / d) := by
            rw [div_pow, ← pow_mul, mul_comm (q / d) q, pow_mul]
        _ = a ^ (q % d) := by
            rw [hb, ← pow_mul, div_eq_mul_inv, ← pow_sub₀ a ha (by omega)]
            congr 1
            omega
    have hmem : q % d ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ q = a ^ t} :=
      ⟨hrpos, a / b ^ (q / d), hpow⟩
    exact absurd (Nat.sInf_le hmem) (not_le.mpr (Nat.mod_lt q hdpos))
  by_cases h1 : ∃ x : F, x ^ q = a
  · rw [if_pos h1]
    have h1mem : 1 ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ q = a ^ t} := by
      obtain ⟨x, hx⟩ := h1
      exact ⟨by norm_num, x, by rw [pow_one]; exact hx⟩
    have hle1 : d ≤ 1 := Nat.sInf_le h1mem
    obtain ⟨hdpos, -, -⟩ := hdmem
    omega
  · rw [if_neg h1]
    have hd1 : d ≠ 1 := by
      intro hd1
      rw [hd1] at hdmem
      obtain ⟨-, x, hx⟩ := hdmem
      rw [pow_one] at hx
      exact h1 ⟨x, hx⟩
    exact (Nat.dvd_prime hq).mp hdvdq |>.resolve_left hd1

set_option synthInstance.maxHeartbeats 200000 in
/-- **Pairing assembly (prime case).** `[F⟮α,β⟯:F] ∈ {1, q, q²}` by
the dependence pattern of `a₁, a₂` in `Fˣ/(Fˣ)^q`. -/
theorem finrank_adjoin_pair_prime {F E : Type*} [Field F] [Field E] [Algebra F E]
    {q : ℕ} (hq : q.Prime) {a1 a2 : F} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η q)
    {α β : E} (hαint : IsIntegral F α) (hβint : IsIntegral F β)
    (hαN : α ^ q = algebraMap F E a1) (hβN : β ^ q = algebraMap F E a2) :
    (Module.finrank F (IntermediateField.adjoin F {α, β}) = 1 ∧
        (∃ x : F, x ^ q = a1) ∧ (∃ y : F, y ^ q = a2)) ∨
    (Module.finrank F (IntermediateField.adjoin F {α, β}) = q ∧
        ¬ ((∃ x : F, x ^ q = a1) ∧ (∃ y : F, y ^ q = a2))) ∨
    (Module.finrank F (IntermediateField.adjoin F {α, β}) = q ^ 2 ∧
        ¬ (∃ x : F, x ^ q = a1) ∧ ¬ (∃ y : F, y ^ q = a2) ∧
        ¬ (∃ i : ℕ, i < q ∧ ∃ c : F, a2 = c ^ q * a1 ^ i) ∧
        ¬ (∃ i : ℕ, i < q ∧ ∃ c : F, a1 = c ^ q * a2 ^ i)) := by
  classical
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  have hα0 : α ≠ 0 := by
    intro h
    apply ha1
    apply FaithfulSMul.algebraMap_injective F E
    rw [← hαN, h, zero_pow hq.pos.ne', map_zero]
  have hβ0 : β ≠ 0 := by
    intro h
    apply ha2
    apply FaithfulSMul.algebraMap_injective F E
    rw [← hβN, h, zero_pow hq.pos.ne', map_zero]
  have hηE : IsPrimitiveRoot (algebraMap F E η) q :=
    hη.map_of_injective (FaithfulSMul.algebraMap_injective F E)
  -- Dependence implies `β ∈ F⟮α⟯`.
  have hβmem_of_dep : ∀ {i : ℕ} {c : F}, a2 = c ^ q * a1 ^ i →
      β ∈ IntermediateField.adjoin F {α} := by
    intro i c hcdep
    have hden : (algebraMap F E c * α ^ i) ^ q = algebraMap F E a2 := by
      rw [mul_pow, ← pow_mul, mul_comm i q, pow_mul, hαN, ← map_pow, ← map_pow,
        ← map_mul, ← hcdep]
    have hratio : (β / (algebraMap F E c * α ^ i)) ^ q = 1 := by
      rw [div_pow, hβN, hden]
      exact div_self ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F E)).mpr ha2)
    obtain ⟨j, -, hj⟩ := hηE.eq_pow_of_pow_eq_one hratio
    have hc0' : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_pow hq.pos.ne', zero_mul] at hcdep
      exact ha2 hcdep
    have hβeq : β = algebraMap F E c * α ^ i * (algebraMap F E η) ^ j := by
      have hXne : algebraMap F E c * α ^ i ≠ 0 := by
        apply mul_ne_zero
        · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F E)).mpr hc0'
        · exact pow_ne_zero i hα0
      rw [hj]
      field_simp
      rw [div_eq_mul_inv]
      exact (mul_inv_cancel₀ ((map_ne_zero_iff _
        (FaithfulSMul.algebraMap_injective F E)).mpr hc0')).symm
    rw [hβeq]
    apply mul_mem
    · apply mul_mem
      · exact (IntermediateField.adjoin F {α}).algebraMap_mem c
      · exact pow_mem (IntermediateField.subset_adjoin F _ (Set.mem_singleton α)) i
    · exact pow_mem ((IntermediateField.adjoin F {α}).algebraMap_mem η) j
  by_cases h1pow : ∃ x : F, x ^ q = a1
  · -- Case A: `a₁` is a power, `α ∈ F`.
    obtain ⟨x, hx⟩ := h1pow
    obtain ⟨y, hy⟩ := exists_algebraMap_eq_pow_of_exists_pow hαN ha1 hq.pos η hη
      (t := 1) ⟨x, by rwa [pow_one]⟩
    have hadj_eq : IntermediateField.adjoin F {α, β} =
        IntermediateField.adjoin F {β} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz | hz
        · rw [hz]
          have hαy : α = algebraMap F E y := by
            rw [hy, pow_one]
          rw [hαy]
          exact (IntermediateField.adjoin F {β}).algebraMap_mem y
        · rw [hz]
          exact IntermediateField.subset_adjoin F _ (Set.mem_singleton β)
      · exact IntermediateField.adjoin.mono F _ _ (by
          intro z hz
          simp only [Set.mem_singleton_iff] at hz
          rw [hz]
          simp)
    have hfinβ := finrank_adjoin_prime_pow_order hq ha2 η hη hβint hβN
    by_cases h2pow : ∃ y : F, y ^ q = a2
    · left
      exact ⟨by rw [hadj_eq, hfinβ, if_pos h2pow], ⟨x, hx⟩, h2pow⟩
    · right
      left
      exact ⟨by rw [hadj_eq, hfinβ, if_neg h2pow], fun h => h2pow h.2⟩
  · -- Case B: `a₁` is not a power, `[F⟮α⟯:F] = q`.
    have ho1 : Module.finrank F (IntermediateField.adjoin F {α}) = q := by
      rw [finrank_adjoin_prime_pow_order hq ha1 η hη hαint hαN, if_neg h1pow]
    by_cases h2pow' : ∃ z : IntermediateField.adjoin F {α},
        z ^ q = algebraMap F (IntermediateField.adjoin F {α}) a2
    · -- Dependence via descent.
      obtain ⟨z, hz⟩ := h2pow'
      obtain ⟨i, hiq, c, hc⟩ := exists_pow_eq_mul_pow_of_mem_adjoin hq ha1 ha2 η hη
        hαint hαN (by
          rw [← IntermediateField.adjoin.finrank hαint]
          exact ho1) hz
      have hβmem : β ∈ IntermediateField.adjoin F {α} := hβmem_of_dep hc
      have hadj_eq : IntermediateField.adjoin F {α, β} =
          IntermediateField.adjoin F {α} := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            exact IntermediateField.subset_adjoin F _ (Set.mem_singleton α)
          · rw [hw]
            exact hβmem
        · exact IntermediateField.adjoin.mono F _ _ (by
            intro w hw
            simp only [Set.mem_singleton_iff] at hw
            rw [hw]
            simp)
      right
      left
      exact ⟨by rw [hadj_eq]; exact ho1, fun h => h1pow h.1⟩
    · -- Independence: both steps have degree `q`.
      right
      right
      -- Step 2 over `F⟮α⟯`.
      have hle : IntermediateField.adjoin F {α} ≤
          IntermediateField.adjoin F {α, β} :=
        IntermediateField.adjoin.mono F _ _ (by
          intro w hw
          simp only [Set.mem_singleton_iff] at hw
          rw [hw]
          simp)
      letI : Algebra (IntermediateField.adjoin F {α})
          (IntermediateField.adjoin F {α, β}) :=
        (IntermediateField.inclusion hle).toRingHom.toAlgebra
      haveI : IsScalarTower F (IntermediateField.adjoin F {α})
          (IntermediateField.adjoin F {α, β}) :=
        IsScalarTower.of_algebraMap_eq' (by
          ext y
          show algebraMap F E y =
            algebraMap (IntermediateField.adjoin F {α}) E
              (algebraMap F (IntermediateField.adjoin F {α}) y)
          exact IsScalarTower.algebraMap_apply F (IntermediateField.adjoin F {α}) E y)
      let β' : IntermediateField.adjoin F {α, β} :=
        ⟨β, IntermediateField.subset_adjoin F _ (by simp)⟩
      have hβ'pow : β' ^ q =
          algebraMap (IntermediateField.adjoin F {α})
            (IntermediateField.adjoin F {α, β})
            (algebraMap F (IntermediateField.adjoin F {α}) a2) := by
        apply Subtype.ext
        show β ^ q = algebraMap F E a2
        exact hβN
      have hβ'int : IsIntegral (IntermediateField.adjoin F {α}) β' := by
        refine ⟨X ^ q - C (algebraMap F (IntermediateField.adjoin F {α}) a2),
          Polynomial.monic_X_pow_sub_C _ hq.pos.ne', ?_⟩
        simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hβ'pow, sub_self]
      have hadjtop : IntermediateField.adjoin (IntermediateField.adjoin F {α}) {β'} =
          ⊤ := by
        rw [eq_top_iff]
        intro z _
        have hz : (z : E) ∈ Algebra.adjoin F {α, β} := by
          have h2 : (z : E) ∈ (IntermediateField.adjoin F {α, β}).toSubalgebra :=
            (IntermediateField.mem_toSubalgebra _ _).mpr z.2
          rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
            (fun w hw => by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with hw | hw
              · rw [hw]
                exact hαint.isAlgebraic
              · rw [hw]
                exact hβint.isAlgebraic)] at h2
        have key : ∀ w ∈ Algebra.adjoin F {α, β},
            ∃ v ∈ Algebra.adjoin (IntermediateField.adjoin F {α}) {β'}, (v : E) = w := by
          intro w hw
          induction hw using Algebra.adjoin_induction with
          | mem w hw =>
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with hw | hw
            · rw [hw]
              exact ⟨algebraMap (IntermediateField.adjoin F {α})
                (IntermediateField.adjoin F {α, β})
                ⟨α, IntermediateField.subset_adjoin F _ (Set.mem_singleton α)⟩,
                Subalgebra.algebraMap_mem _ _, by
                show (α : E) = α
                rfl⟩
            · rw [hw]
              exact ⟨β', Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩
          | algebraMap r =>
            exact ⟨algebraMap (IntermediateField.adjoin F {α})
                (IntermediateField.adjoin F {α, β})
                (algebraMap F (IntermediateField.adjoin F {α}) r),
              Subalgebra.algebraMap_mem _ _, by
              show algebraMap (IntermediateField.adjoin F {α}) E
                  (algebraMap F (IntermediateField.adjoin F {α}) r) =
                algebraMap F E r
              exact (IsScalarTower.algebraMap_apply F (IntermediateField.adjoin F {α}) E r).symm⟩
          | add x y _ _ ihx ihy =>
            obtain ⟨vx, hvx, hx⟩ := ihx
            obtain ⟨vy, hvy, hy⟩ := ihy
            exact ⟨vx + vy, add_mem hvx hvy, by simp [hx, hy]⟩
          | mul x y _ _ ihx ihy =>
            obtain ⟨vx, hvx, hx⟩ := ihx
            obtain ⟨vy, hvy, hy⟩ := ihy
            exact ⟨vx * vy, mul_mem hvx hvy, by simp [hx, hy]⟩
        obtain ⟨v, hv, hvz⟩ := key _ hz
        have hvz' : v = z := Subtype.ext hvz
        rw [← hvz']
        rw [← IntermediateField.mem_toSubalgebra]
        show v ∈ (IntermediateField.adjoin (IntermediateField.adjoin F {α}) {β'}).toSubalgebra
        rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun w hw => by
          rw [Set.mem_singleton_iff] at hw
          rw [hw]
          exact hβ'int.isAlgebraic)]
        exact hv
      have hstep2 : Module.finrank (IntermediateField.adjoin F {α})
          (IntermediateField.adjoin F {α, β}) = q := by
        have hord := finrank_adjoin_prime_pow_order (F := IntermediateField.adjoin F {α})
          (E := IntermediateField.adjoin F {α, β}) hq
          (a := algebraMap F (IntermediateField.adjoin F {α}) a2)
          (by
            exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F _)).mpr ha2)
          (algebraMap F (IntermediateField.adjoin F {α}) η)
          (hη.map_of_injective (FaithfulSMul.algebraMap_injective F _))
          hβ'int hβ'pow
        rw [hadjtop, IntermediateField.finrank_top', if_neg h2pow'] at hord
        exact hord
      have htower : Module.finrank F (IntermediateField.adjoin F {α, β}) =
          Module.finrank F (IntermediateField.adjoin F {α}) *
            Module.finrank (IntermediateField.adjoin F {α})
              (IntermediateField.adjoin F {α, β}) :=
        (Module.finrank_mul_finrank F _ _).symm
      refine ⟨by rw [htower, ho1, hstep2, pow_two], h1pow, ?_, ?_, ?_⟩
      · intro h2powF
        apply h2pow'
        obtain ⟨y, hy⟩ := h2powF
        exact ⟨algebraMap F (IntermediateField.adjoin F {α}) y, by
          rw [← map_pow, hy]⟩
      · intro hdep
        obtain ⟨i, -, c, hc⟩ := hdep
        exact h2pow' ⟨⟨β, hβmem_of_dep hc⟩, by
          apply Subtype.ext
          show β ^ q = algebraMap F E a2
          exact hβN⟩
      · intro hdep
        rcases depends_symm hq ha1 ha2 hdep with hpow | hdep'
        · exact h1pow hpow
        · obtain ⟨i, -, c, hc⟩ := hdep'
          exact h2pow' ⟨⟨β, hβmem_of_dep hc⟩, by
            apply Subtype.ext
            show β ^ q = algebraMap F E a2
            exact hβN⟩

end ProofGen.Erdos479
