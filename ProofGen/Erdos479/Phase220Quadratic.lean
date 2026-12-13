module

public import ProofGen.Erdos479.Phase174ConductorGroup
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Erdős Problem 479: Phase 220 — the quadratic stratum `j = ℓ`

## Honest status of the `j = ℓ` identification for the *old* value

`powResidueVal169 p ℓ a` (Phase 169) is `Classical.choose` of
`exists_powResidueVal169`, whose predicate is only:
`z^(2ℓ) = 1`, `z = 1 ↔ a^((p-1)/(2ℓ)) = 1` in `ZMod p`, and
`a = 4 → z^ℓ = 1`. **That spec does not determine `z^ℓ`** (KUM_B §0):
for a fixed triple `(p, ℓ, a)` with `a` a quadratic nonresidue but
`a^((p-1)/(2ℓ)) ≠ 1`, both a primitive `2ℓ`-th root (canonical
`z^ℓ = -1`) and a primitive `ℓ`-th root `≠ 1` (with `z^ℓ = 1`)
satisfy all three clauses. Hence `(powResidueVal169 p ℓ a)^ℓ =
(a/p)` is *not provable from the Phase 169 spec*, and no argument
from `z^(2ℓ) = 1` alone can prove it. What the old spec does give
(proved below, §1): `(z^ℓ)² = 1`, i.e. `z^ℓ ∈ {1, -1}`, and
`a^((p-1)/(2ℓ)) = 1 → z^ℓ = 1`.

## What is proved here (canonical value, Tier A for Goal 1)

Following KUM_B R1/R4, we build the *strengthened* existential
`exists_powResidueValC220`: same construction as Phase 169 (value
`ζ^t` for a generator `g` of `(ZMod p)ˣ` with `g^t = a`), plus the
fourth clause `z^ℓ = ((quadraticCharFun (ZMod p) a : ℤ) : ℂ)`.
The clause is invariant under the choice of `g` (changing `g`
multiplies `t` by an odd unit mod `p-1`, preserving parity), and
`(-1)^t = 1` iff `t` is even iff `a` is a square mod `p`.
`powResidueValC220` is the `Classical.choose` of this stronger
predicate, so its spec includes the quadratic clause by
construction. Theorem `pow_l_eq_quadratic220` is that clause;
`powResidueValC220` also satisfies the three Phase 169 clauses,
so the Phase 169 downstream arguments replay for the `C` sums.

## Analytic assembly (Goals 2–3, conditional Tier B)

Proved unconditionally: the canonical stratum sum equals the
Legendre-symbol sum (`kummerCharSumC220_at_l_eq_quadSum220`), its
trivial bound `‖S_ℓ‖ ≤ #AP ≤ X/(2ℓ) + 1`, and the ψ-level
single-term bound from `primAbsSum166` plus the Phase 174
lift/correction bound (`norm_psiChi_liftChar174_le220`).

Named (not proved): `HasKroneckerChar220` (quadratic reciprocity
packaged as: `(a/·)` is a fixed Dirichlet character — Mathlib has
`legendreSym.quadratic_reciprocity` but no Kronecker Dirichlet
character) and `QuadGrouping220` (Kronecker + AP orthogonality at
modulus `lcm(2ℓ, m)` + twisted π↔ψ conversion, bounding the prime
sum by `L·primAbsSum166 L X + ω(L)·log X + √X`). Under those two
named inputs and the named analytic input `BVChi166 A C`,
`norm_S_l_le220` and the per-level assembly
`quadratic_stratum_le220` follow. Summing the per-level BV bound
over all levels `ℓ ≤ √X·log X` is *not* claimed: the same
primitive character (e.g. `χ_a` itself, at `ψ = 1`) recurs across
levels, so the summed assembly needs a multiplicity-weighted
grouping not formalised here (blocker recorded in the header of
the final report). Erdős 479 remains open; no infinitude claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The canonical Kummer value and its quadratic clause -/

/-- The quadratic character value `quadraticCharFun` on `ZMod p`,
as an integer: `0` at `0`, `1` on squares, `-1` otherwise. For
prime `p` this is the Legendre symbol `(a/p)`. -/
noncomputable def quadVal220 (p : ℕ) (a : ℤ) : ℤ :=
  quadraticCharFun (ZMod p) (a : ZMod p)

/-- `quadVal220 p a = 1` iff `a` is a nonzero square mod `p`;
`quadVal220 p a = -1` iff `a` is a nonzero nonsquare mod `p`. -/
theorem quadVal220_eq_one_iff {p : ℕ} {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    quadVal220 p a = 1 ↔ IsSquare (a : ZMod p) := by
  unfold quadVal220 quadraticCharFun
  rw [ite_eq_right ha]
  constructor
  · intro h
    by_cases hsq : IsSquare (a : ZMod p)
    · exact hsq
    · rw [ite_eq_right hsq] at h
      norm_num at h
  · intro hsq
    rw [ite_eq_left hsq]

theorem quadVal220_eq_neg_one_iff {p : ℕ} {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    quadVal220 p a = -1 ↔ ¬ IsSquare (a : ZMod p) := by
  unfold quadVal220 quadraticCharFun
  rw [ite_eq_right ha]
  constructor
  · intro h hsq
    rw [ite_eq_left hsq] at h
    norm_num at h
  · intro hnsq
    rw [ite_eq_right hnsq]

/-- **Existence of the canonical Kummer value with quadratic clause.**
Same construction as `exists_powResidueVal169`, with the fourth
clause `z^ℓ = (quadVal220 p a : ℂ)`. -/
theorem exists_powResidueValC220 (p ℓ : ℕ) (a : ℤ) :
    ∃ z : ℂ, (0 < ℓ → p.Prime → 2 * ℓ ∣ p - 1 → (a : ZMod p) ≠ 0 →
      z ^ (2 * ℓ) = 1 ∧ (z = 1 ↔ (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) ∧
        (a = 4 → z ^ ℓ = 1) ∧ z ^ ℓ = ((quadVal220 p a : ℤ) : ℂ)) := by
  classical
  by_cases hcond : 0 < ℓ ∧ p.Prime ∧ 2 * ℓ ∣ p - 1 ∧ (a : ZMod p) ≠ 0
  · obtain ⟨hℓpos, hp, hdvd, ha⟩ := hcond
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
      (inferInstance : IsCyclic (ZMod p)ˣ)
    have hordg : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient p, Nat.totient_prime hp]
    obtain ⟨u, hu⟩ := (isUnit_iff_ne_zero.mpr ha)
    have humem : u ∈ Subgroup.zpowers g := by rw [hg]; exact Subgroup.mem_top u
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp
      ((mem_zpowers_iff_mem_range_orderOf).mp humem)
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * ℓ : ℕ)) with hζdef
    have hζ : IsPrimitiveRoot ζ (2 * ℓ) :=
      Complex.isPrimitiveRoot_exp _ (by omega)
    have hp3 : 3 ≤ p := by
      have h2ℓle : 2 * ℓ ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
      have := hp.two_le
      omega
    have hord2 : (2 : ℤ) ∣ (orderOf g : ℤ) := by
      rw [hordg]
      have hev : Even (p - 1) := by
        obtain ⟨c, hc⟩ := hp.odd_of_ne_two (by omega)
        refine ⟨c, by omega⟩
      obtain ⟨c, hc⟩ := hev
      exact ⟨(c : ℤ), by omega⟩
    refine ⟨ζ ^ t, fun _ _ _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [← pow_mul, mul_comm t (2 * ℓ), pow_mul, hζ.pow_eq_one, one_pow]
    · set m : ℕ := (p - 1) / (2 * ℓ) with hmdef
      have hmpos : 0 < m :=
        Nat.div_pos (Nat.le_of_dvd (by have := hp.two_le; omega) hdvd)
          (by omega)
      have hpm : 2 * ℓ * m = p - 1 := Nat.mul_div_cancel' hdvd
      have hiff1 : (ζ ^ t = 1) ↔ 2 * ℓ ∣ t := hζ.pow_eq_one_iff_dvd t
      have hiff2 : ((a : ZMod p) ^ m = 1) ↔ 2 * ℓ ∣ t := by
        have hpow_eq : (a : ZMod p) ^ m = ((g ^ (t * m) : (ZMod p)ˣ) : ZMod p) := by
          rw [← hu, ← ht]
          simp [Units.val_pow_eq_pow_val, pow_mul]
        rw [hpow_eq]
        constructor
        · intro h1
          have hgu : g ^ (t * m) = 1 := by
            apply Units.ext
            rw [Units.val_pow_eq_pow_val] at h1 ⊢
            exact h1
          have hdvd1 : orderOf g ∣ t * m :=
            (orderOf_dvd_iff_pow_eq_one).mpr hgu
          rw [hordg, ← hpm] at hdvd1
          exact (Nat.mul_dvd_mul_iff_right hmpos).mp hdvd1
        · intro h2t
          have hdvd1 : orderOf g ∣ t * m := by
            rw [hordg, ← hpm]
            obtain ⟨c, hc⟩ := h2t
            exact ⟨c, by rw [hc]; ring⟩
          have hgu : g ^ (t * m) = 1 :=
            (orderOf_dvd_iff_pow_eq_one).mp hdvd1
          have := congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hgu
          simpa [Units.val_pow_eq_pow_val] using this
      exact hiff1.trans hiff2.symm
    · -- `a = 4` clause (Phase 169 argument): `2 ∣ t`.
      intro ha4
      have h2ne : (2 : ZMod p) ≠ 0 := by
        have h2p : ((2 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          have := Nat.le_of_dvd (by norm_num) hd
          omega
        exact_mod_cast h2p
      obtain ⟨w, hw⟩ := (isUnit_iff_ne_zero.mpr h2ne)
      have hwmem : w ∈ Subgroup.zpowers g := by rw [hg]; exact Subgroup.mem_top w
      obtain ⟨s, -, hs⟩ := Finset.mem_image.mp
        ((mem_zpowers_iff_mem_range_orderOf).mp hwmem)
      have huw : u = w ^ 2 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, hw, hu]
        have hcast : ((a : ℤ) : ZMod p) = 4 := by rw [ha4]; norm_num
        rw [hcast]
        norm_num
      have hteq : g ^ t = g ^ (2 * s) := by
        calc g ^ t = u := ht
          _ = w ^ 2 := huw
          _ = (g ^ s) ^ 2 := by rw [hs]
          _ = g ^ (2 * s) := by rw [← pow_mul, mul_comm s 2]
      have hmodeq : t ≡ 2 * s [MOD orderOf g] :=
        (pow_eq_pow_iff_modEq).mp hteq
      have h2tZ : ((2 : ℕ) : ℤ) ∣ (t : ℤ) := by
        have hdvd := hmodeq.dvd
        have h2sub : (2 : ℤ) ∣ ((2 * s : ℕ) : ℤ) - (t : ℤ) :=
          dvd_trans hord2 hdvd
        obtain ⟨c, hc⟩ := h2sub
        refine ⟨(s : ℤ) - c, ?_⟩
        push_cast at hc ⊢
        linarith [hc]
      have h2t : 2 ∣ t := Int.natCast_dvd_natCast.mp h2tZ
      have hζtℓ : ζ ^ (t * ℓ) = 1 := by
        rw [hζ.pow_eq_one_iff_dvd]
        obtain ⟨c, hc⟩ := h2t
        exact ⟨c, by rw [hc]; ring⟩
      calc (ζ ^ t) ^ ℓ = ζ ^ (t * ℓ) := (pow_mul ζ t ℓ).symm
        _ = 1 := hζtℓ
    · -- Quadratic clause: `(ζ^t)^ℓ = (-1)^t`, and parity of `t`
      -- is squareness of `a` in `ZMod p`.
      have hζl : ζ ^ ℓ = -1 := by
        have hsq1 : (ζ ^ ℓ) ^ 2 = 1 := by
          calc (ζ ^ ℓ) ^ 2 = ζ ^ (2 * ℓ) := by
                rw [← pow_mul, mul_comm ℓ 2]
            _ = 1 := hζ.pow_eq_one
        have hne1 : ζ ^ ℓ ≠ 1 := by
          intro h1
          have hd : 2 * ℓ ∣ ℓ := (hζ.pow_eq_one_iff_dvd ℓ).mp h1
          have hle := Nat.le_of_dvd hℓpos hd
          omega
        rcases sq_eq_one_iff.mp hsq1 with h | h
        · exact absurd h hne1
        · exact h
      have hzpowl : (ζ ^ t) ^ ℓ = (-1 : ℂ) ^ t := by
        calc (ζ ^ t) ^ ℓ = ζ ^ (t * ℓ) := (pow_mul ζ t ℓ).symm
          _ = (ζ ^ ℓ) ^ t := by rw [mul_comm t ℓ, pow_mul]
          _ = (-1 : ℂ) ^ t := by rw [hζl]
      have hEvenSq : Even t ↔ IsSquare (a : ZMod p) := by
        constructor
        · rintro ⟨s, hs⟩
          refine ⟨((g ^ s : (ZMod p)ˣ) : ZMod p), ?_⟩
          have h1 : (a : ZMod p) = ((g ^ t : (ZMod p)ˣ) : ZMod p) := by
            rw [ht, hu]
          have h2 : ((g ^ t : (ZMod p)ˣ) : ZMod p)
              = ((g ^ s : (ZMod p)ˣ) : ZMod p) * ((g ^ s : (ZMod p)ˣ) : ZMod p) := by
            rw [Units.val_pow_eq_pow_val, hs, pow_add, Units.val_pow_eq_pow_val]
          rw [h1, h2]
        · intro hsq
          obtain ⟨w0, hw0⟩ := hsq
          have hwne : w0 ≠ 0 := by
            intro hwz
            apply ha
            rw [hw0, hwz]
            simp
          obtain ⟨v, hv⟩ := (isUnit_iff_ne_zero.mpr hwne)
          have hvmem : v ∈ Subgroup.zpowers g := by
            rw [hg]; exact Subgroup.mem_top v
          obtain ⟨s, -, hs⟩ := Finset.mem_image.mp
            ((mem_zpowers_iff_mem_range_orderOf).mp hvmem)
          have huv : u = v ^ 2 := by
            apply Units.ext
            rw [Units.val_pow_eq_pow_val, hv, hu, hw0]
            ring
          have hteq : g ^ t = g ^ (2 * s) := by
            calc g ^ t = u := ht
              _ = v ^ 2 := huv
              _ = (g ^ s) ^ 2 := by rw [hs]
              _ = g ^ (2 * s) := by rw [← pow_mul, mul_comm s 2]
          have hmodeq : t ≡ 2 * s [MOD orderOf g] :=
            (pow_eq_pow_iff_modEq).mp hteq
          have h2tZ : ((2 : ℕ) : ℤ) ∣ (t : ℤ) := by
            have hdvd := hmodeq.dvd
            have h2sub : (2 : ℤ) ∣ ((2 * s : ℕ) : ℤ) - (t : ℤ) :=
              dvd_trans hord2 hdvd
            obtain ⟨c, hc⟩ := h2sub
            refine ⟨(s : ℤ) - c, ?_⟩
            push_cast at hc ⊢
            linarith [hc]
          have h2t : 2 ∣ t := Int.natCast_dvd_natCast.mp h2tZ
          exact even_iff_two_dvd.mpr h2t
      by_cases hE : Even t
      · have hsq : IsSquare (a : ZMod p) := hEvenSq.mp hE
        have hleg : quadVal220 p a = 1 := by
          unfold quadVal220 quadraticCharFun
          rw [ite_eq_right ha, ite_eq_left hsq]
        obtain ⟨s, hs⟩ := hE
        have hpow : (-1 : ℂ) ^ t = 1 := by
          rw [hs, ← two_mul, pow_mul]
          simp
        rw [hzpowl, hpow, hleg]
        norm_num
      · have hnsq : ¬ IsSquare (a : ZMod p) := fun h => hE (hEvenSq.mpr h)
        have hleg : quadVal220 p a = -1 := by
          unfold quadVal220 quadraticCharFun
          rw [ite_eq_right ha, ite_eq_right hnsq]
        have hodd : Odd t := Nat.not_even_iff_odd.mp hE
        obtain ⟨s, hs⟩ := hodd
        have hpow : (-1 : ℂ) ^ t = -1 := by
          rw [hs, pow_add, pow_mul]
          simp
        rw [hzpowl, hpow, hleg]
        norm_num
  · refine ⟨1, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hcond⟩

/-- The canonical Kummer character value (Phase 220): the chosen
witness of `exists_powResidueValC220`. Unlike `powResidueVal169`,
its chosen spec includes the quadratic clause at `j = ℓ`. -/
noncomputable def powResidueValC220 (p ℓ : ℕ) (a : ℤ) : ℂ :=
  Classical.choose (exists_powResidueValC220 p ℓ a)

/-- Spec of the canonical value: the three Phase 169 clauses plus
the quadratic clause. -/
theorem powResidueValC220_spec (p ℓ : ℕ) (a : ℤ) (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) (ha : (a : ZMod p) ≠ 0) :
    (powResidueValC220 p ℓ a) ^ (2 * ℓ) = 1 ∧
      ((powResidueValC220 p ℓ a) = 1 ↔ (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) ∧
        (a = 4 → (powResidueValC220 p ℓ a) ^ ℓ = 1) ∧
        (powResidueValC220 p ℓ a) ^ ℓ = ((quadVal220 p a : ℤ) : ℂ) :=
  Classical.choose_spec (exists_powResidueValC220 p ℓ a) hℓ hp hdvd ha

/-- **Goal 1 (`pow_l_eq_quadratic220`):** for the canonical value,
`z_p^ℓ` is the quadratic character value `(a/p)`. -/
theorem pow_l_eq_quadratic220 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    (powResidueValC220 p ℓ a) ^ ℓ = ((quadVal220 p a : ℤ) : ℂ) :=
  (powResidueValC220_spec p ℓ a hℓ hp hdvd ha).2.2.2

/-- Goal 1, sign form: `z_p^ℓ = 1` iff `a` is a square mod `p`
(under the canonical hypotheses); `z_p^ℓ = -1` iff not. -/
theorem pow_l_eq_one_iff220 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    (powResidueValC220 p ℓ a) ^ ℓ = 1 ↔ IsSquare (a : ZMod p) := by
  rw [pow_l_eq_quadratic220 hℓ hp hdvd ha]
  constructor
  · intro h1
    have h2 : quadVal220 p a = 1 := by
      have h1' : ((quadVal220 p a : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
        rw [h1]; norm_num
      exact_mod_cast h1'
    exact (quadVal220_eq_one_iff ha).mp h2
  · intro hsq
    rw [(quadVal220_eq_one_iff ha).mpr hsq]
    norm_num

theorem pow_l_eq_neg_one_iff220 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    (powResidueValC220 p ℓ a) ^ ℓ = -1 ↔ ¬ IsSquare (a : ZMod p) := by
  rw [pow_l_eq_quadratic220 hℓ hp hdvd ha]
  constructor
  · intro h1
    have h2 : quadVal220 p a = -1 := by
      have h1' : ((quadVal220 p a : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
        rw [h1]; norm_num
      exact_mod_cast h1'
    exact (quadVal220_eq_neg_one_iff ha).mp h2
  · intro hnsq
    rw [(quadVal220_eq_neg_one_iff ha).mpr hnsq]
    norm_num

/-- What the *old* Phase 169 spec gives at `j = ℓ`: `(z^ℓ)² = 1`,
so `z^ℓ ∈ {1, -1}`. The value is not determined by that spec
(see header countermodel), unlike the canonical value above. -/
theorem powResidueVal169_pow_l_sq220 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    ((powResidueVal169 p ℓ a) ^ ℓ) ^ 2 = 1 := by
  obtain ⟨hzpow, -, -⟩ := powResidueVal169_spec p ℓ a hℓ hp hdvd ha
  calc ((powResidueVal169 p ℓ a) ^ ℓ) ^ 2
      = (powResidueVal169 p ℓ a) ^ (2 * ℓ) := by
        rw [← pow_mul, mul_comm ℓ 2]
    _ = 1 := hzpow

/-- One direction for the old value: if `a^((p-1)/(2ℓ)) = 1` then
`(powResidueVal169 p ℓ a)^ℓ = 1` (since then `z = 1`). The
converse identification with squareness is not available from
the old spec. -/
theorem powResidueVal169_pow_l_eq_one_of_pow_eq_one220 {p ℓ : ℕ} (hℓ : 0 < ℓ)
    (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (h1 : (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) :
    (powResidueVal169 p ℓ a) ^ ℓ = 1 := by
  obtain ⟨-, hziff, -⟩ := powResidueVal169_spec p ℓ a hℓ hp hdvd ha
  rw [hziff.mpr h1, one_pow]

/-! ## 2. The canonical stratum sum equals the quadratic-character sum -/

/-- Canonical Kummer character sum: `∑_p (powResidueValC220 p ℓ a)^j`
over the AP finset. -/
noncomputable def kummerCharSumC220 (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) (j : ℕ) : ℂ :=
  ∑ p ∈ apFinset169 X ℓ E, (powResidueValC220 p ℓ a) ^ j

/-- The quadratic-character sum over the AP finset:
`∑_p (a/p)` (Legendre symbol values, as complex numbers). -/
noncomputable def quadSum220 (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) : ℂ :=
  ∑ p ∈ apFinset169 X ℓ E, ((quadVal220 p a : ℤ) : ℂ)

/-- **Stratum identification:** the canonical `j = ℓ` Kummer sum is
exactly the quadratic character sum over the AP finset. -/
theorem kummerCharSumC220_at_l_eq_quadSum220 {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ}
    {E : Finset ℕ} (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    kummerCharSumC220 X ℓ a E ℓ = quadSum220 X ℓ a E := by
  unfold kummerCharSumC220 quadSum220
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  exact pow_l_eq_quadratic220 hℓ hpprime hdvd (haE p hp)

/-- For `a = 4` the canonical stratum is principal (same as old):
`S_ℓ^{(4)} = #AP`, from clause 3 of the canonical spec. -/
theorem kummerCharSumC220_four_at_l220 {X ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℤ) :
    kummerCharSumC220 X ℓ (4 : ℤ) (E4' ℓ k) ℓ =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) := by
  unfold kummerCharSumC220
  calc (∑ p ∈ apFinset169 X ℓ (E4' ℓ k), (powResidueValC220 p ℓ (4 : ℤ)) ^ ℓ)
      = ∑ _p ∈ apFinset169 X ℓ (E4' ℓ k), (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
        have ha : ((4 : ℤ) : ZMod p) ≠ 0 :=
          four_intCast_ne_zero_of_not_mem_E4' hℓ k hpprime hpE
        exact (powResidueValC220_spec p ℓ (4 : ℤ) hℓ.pos hpprime hdvd ha).2.2.1 rfl
    _ = ((apFinset169 X ℓ (E4' ℓ k)).card : ℂ) := by simp

/-- Each quadratic character value cast to `ℂ` has norm `≤ 1`. -/
theorem norm_quadVal220_cast_le_one (p : ℕ) (a : ℤ) :
    ‖((quadVal220 p a : ℤ) : ℂ)‖ ≤ 1 := by
  by_cases h0 : (a : ZMod p) = 0
  · have hval : quadVal220 p a = 0 := by
      unfold quadVal220 quadraticCharFun
      rw [ite_eq_left h0]
    rw [hval]
    norm_num
  · by_cases hsq : IsSquare (a : ZMod p)
    · rw [(quadVal220_eq_one_iff h0).mpr hsq]
      norm_num
    · rw [(quadVal220_eq_neg_one_iff h0).mpr hsq]
      norm_num

/-- Trivial bound: `‖quadSum‖ ≤ #AP`. -/
theorem norm_quadSum220_le_card220 (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) :
    ‖quadSum220 X ℓ a E‖ ≤ ((apFinset169 X ℓ E).card : ℝ) := by
  unfold quadSum220
  refine (norm_sum_le _ _).trans ?_
  calc (∑ p ∈ apFinset169 X ℓ E, ‖((quadVal220 p a : ℤ) : ℂ)‖)
      ≤ ∑ _p ∈ apFinset169 X ℓ E, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => norm_quadVal220_cast_le_one p a
    _ = ((apFinset169 X ℓ E).card : ℝ) := by simp

/-- **Unconditional trivial bound for the canonical stratum:**
`‖S_ℓ‖ ≤ X/(2ℓ) + 1` (Phase 172 AP count bound). -/
theorem norm_kummerCharSumC220_at_l_le220 {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ}
    {E : Finset ℕ} (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    ‖kummerCharSumC220 X ℓ a E ℓ‖ ≤ (X : ℝ) / (2 * (ℓ : ℝ)) + 1 := by
  rw [kummerCharSumC220_at_l_eq_quadSum220 hℓ haE]
  exact (norm_quadSum220_le_card220 X ℓ a E).trans (apFinset169_card_le172 hℓ E)

/-- Trivial bound specialised to the live exception set `Ek' ℓ k`. -/
theorem norm_kummerCharSumC220_at_l_Ek'_le220 {X ℓ : ℕ} (hℓ : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) :
    ‖kummerCharSumC220 X ℓ k (Ek' ℓ k) ℓ‖ ≤ (X : ℝ) / (2 * (ℓ : ℝ)) + 1 := by
  refine norm_kummerCharSumC220_at_l_le220 hℓ.pos (a := k) (E := Ek' ℓ k) ?_
  intro p hp
  obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
  exact k_intCast_ne_zero_of_not_mem_Ek' hℓ hk hpprime hpE

/-! ## 3. ψ-level input: single-term bound from `primAbsSum166` and Phase 174 lifting -/

/-- **Single-term bound:** a primitive character's `‖ψ(X, χ)‖/φ(d)`
is at most the full averaged sum `primAbsSum166 Q X` (all terms
nonnegative, `d ∈ [2, Q]`). -/
theorem norm_psiChi_div_totient_le_primAbsSum220 {d Q X : ℕ} (hd2 : 2 ≤ d)
    (hdQ : d ≤ Q) {ψ : DirichletCharacter ℂ d} (hψ : ψ.IsPrimitive) :
    ‖psiChi X ψ‖ / (d.totient : ℝ) ≤ primAbsSum166 Q X := by
  have hnn : ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
      0 ≤ ‖psiChi X χ‖ / (q.totient : ℝ) :=
    fun q χ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have h1 : ‖psiChi X ψ‖ / (d.totient : ℝ)
      ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
          ‖psiChi X χ‖ / (d.totient : ℝ) :=
    Finset.single_le_sum (fun χ _ => hnn d χ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ⟩)
  have h2 : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
          ‖psiChi X χ‖ / (d.totient : ℝ))
      ≤ ∑ q ∈ Finset.Icc 2 Q,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖psiChi X χ‖ / (q.totient : ℝ) :=
    Finset.single_le_sum
      (f := fun q : ℕ => ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖psiChi X χ‖ / (q.totient : ℝ))
      (fun q _ => Finset.sum_nonneg fun χ _ => hnn q χ)
      (Finset.mem_Icc.mpr ⟨hd2, hdQ⟩)
  exact h1.trans h2

/-- **Primitive ψ bound from the averaged BV sum:**
`‖ψ(X, χ)‖ ≤ φ(d) · primAbsSum166 Q X` for primitive `χ` mod `d ≤ Q`. -/
theorem norm_psiChi_le_primAbsSum220 {d Q X : ℕ} (hd2 : 2 ≤ d) (hdQ : d ≤ Q)
    {ψ : DirichletCharacter ℂ d} (hψ : ψ.IsPrimitive) :
    ‖psiChi X ψ‖ ≤ (d.totient : ℝ) * primAbsSum166 Q X := by
  have hφpos : (0 : ℝ) < (d.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have h := norm_psiChi_div_totient_le_primAbsSum220 (X := X) hd2 hdQ hψ
  rw [div_le_iff₀ hφpos] at h
  rw [mul_comm] at h
  exact h

/-- **Lifted ψ bound (Phase 174 grouping at term level):** for a
primitive `ψ` mod `d ∣ q`, the lifted character satisfies
`‖ψ(X, ψ↑q)‖ ≤ φ(d)·primAbsSum166 Q X + ω(q)·log X`, combining the
single-term bound with `psiChi_changeLevel_eq_sub_correction174`
and `correction_norm_le174`. -/
theorem norm_psiChi_liftChar174_le220 {q d Q X : ℕ} [NeZero q] (hd : d ∣ q)
    (hd2 : 2 ≤ d) (hdQ : d ≤ Q) {ψ : DirichletCharacter ℂ d} (hψ : ψ.IsPrimitive) :
    ‖psiChi X (liftChar174 q d ψ)‖
      ≤ (d.totient : ℝ) * primAbsSum166 Q X
        + (q.primeFactors.card : ℝ) * Real.log X := by
  rw [liftChar174_eq hd ψ, psiChi_changeLevel_eq_sub_correction174 hd ψ X]
  refine (norm_sub_le _ _).trans (add_le_add
    (norm_psiChi_le_primAbsSum220 hd2 hdQ hψ) ?_)
  exact correction_norm_le174 ψ X

/-- Crude bound `ω(n) ≤ n` (as reals), for `n ≥ 1`. -/
theorem primeFactors_card_cast_le220 {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ (n : ℝ) := by
  have hsub : n.primeFactors ⊆ Finset.Icc 1 n := by
    intro p hp
    obtain ⟨-, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_Icc.mpr ⟨Nat.Prime.pos (Nat.mem_primeFactors.mp hp).1,
      Nat.le_of_dvd hn hpdvd⟩
  have hcard : n.primeFactors.card ≤ n := by
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  exact_mod_cast hcard

/-! ## 4. Named inputs and the BV assembly (Goals 2–3) -/

/-- **Named input (quadratic reciprocity, packaged):** for fixed
`a`, the Legendre symbol `(a/·)` is a fixed-modulus Dirichlet
character `χ` (Kronecker character of `ℚ(√a)`). Mathlib has
`legendreSym.quadratic_reciprocity` but no construction of this
Dirichlet character, so existence is named, not proved here. -/
def HasKroneckerChar220 (a : ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ χ : DirichletCharacter ℂ m,
    ∀ p : ℕ, p.Prime → Nat.Coprime p m → (a : ZMod p) ≠ 0 →
      χ (p : ZMod m) = ((quadVal220 p a : ℤ) : ℂ)

/-- Combined modulus for the quadratic stratum at level `ℓ` with
Kronecker modulus `m`: `L = lcm(2ℓ, m)`. -/
noncomputable def quadModulus220 (ℓ m : ℕ) : ℕ :=
  Nat.lcm (2 * ℓ) m

/-- `L = lcm(2ℓ, m) ≤ 2ℓ·m`. -/
theorem quadModulus220_le (ℓ m : ℕ) : quadModulus220 ℓ m ≤ 2 * ℓ * m := by
  unfold quadModulus220
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · rw [hℓ]; simp
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm]; simp
    · exact Nat.le_of_dvd (by positivity) (Nat.lcm_dvd_mul _ _)

/-- **Named grouping/conversion input (not proved):** the
quadratic prime sum over the AP finset is bounded by
`L·primAbsSum166 L X + ω(L)·log X + √X` at `L = lcm(2ℓ, m)`.
This packages: `HasKroneckerChar220`, AP orthogonality mod `2ℓ`
at modulus `L`, Phase 174 conductor grouping
(`norm_psiChi_liftChar174_le220` above is its ψ-level term), and
the twisted π↔ψ conversion (the `√X` small-prime term). -/
def QuadGrouping220 (a : ℤ) (m : ℕ) : Prop :=
  ∀ (X ℓ : ℕ) (E : Finset ℕ), ℓ.Prime → 3 ≤ ℓ →
    (∀ p ∈ apFinset169 X ℓ E, Nat.Coprime p m) →
    (∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) →
    ‖quadSum220 X ℓ a E‖
      ≤ (quadModulus220 ℓ m : ℝ) * primAbsSum166 (quadModulus220 ℓ m) X
        + ((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
        + Real.sqrt X

/-- **Goal 2 (`norm_S_l_le220`):** under the named grouping input
`QuadGrouping220 a m` and the named BV input `BVChi166 A C`, at
modulus `L = lcm(2ℓ, m)` in BV range,
`‖S_ℓ‖ ≤ L·C·X/(log X)^A + ω(L)·log X + √X`. -/
theorem norm_S_l_le220 {A : ℕ} {C : ℝ} (hBV : BVChi166 A C) {a : ℤ} {m : ℕ}
    (hgroup : QuadGrouping220 a m) {X ℓ : ℕ} {E : Finset ℕ}
    (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hX : 2 ≤ X)
    (hcopE : ∀ p ∈ apFinset169 X ℓ E, Nat.Coprime p m)
    (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0)
    (hL : 1 ≤ quadModulus220 ℓ m)
    (hrange : (quadModulus220 ℓ m : ℝ)
      ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1)) :
    ‖kummerCharSumC220 X ℓ a E ℓ‖
      ≤ (quadModulus220 ℓ m : ℝ) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
        + ((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
        + Real.sqrt X := by
  unfold BVChi166 at hBV
  have hprim : primAbsSum166 (quadModulus220 ℓ m) X
      ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
    hBV X (quadModulus220 ℓ m) hL hX hrange
  rw [kummerCharSumC220_at_l_eq_quadSum220 hℓ.pos haE]
  refine (hgroup X ℓ E hℓ hℓ3 hcopE haE).trans ?_
  have hmul : (quadModulus220 ℓ m : ℝ) * primAbsSum166 (quadModulus220 ℓ m) X
      ≤ (quadModulus220 ℓ m : ℝ) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
    mul_le_mul_of_nonneg_left hprim (Nat.cast_nonneg _)
  linarith [hmul]

/-- **Goal 2, crude modulus form:** with `L ≤ 2ℓ·m` and `ω(L) ≤ L`,
`‖S_ℓ‖ ≤ 2ℓ·m·C·X/(log X)^A + 2ℓ·m·log X + √X` (same inputs). -/
theorem norm_S_l_le220' {A : ℕ} {C : ℝ} (hBV : BVChi166 A C) {a : ℤ} {m : ℕ}
    (hgroup : QuadGrouping220 a m) {X ℓ : ℕ} {E : Finset ℕ}
    (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hX : 2 ≤ X)
    (hcopE : ∀ p ∈ apFinset169 X ℓ E, Nat.Coprime p m)
    (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0)
    (hL : 1 ≤ quadModulus220 ℓ m)
    (hrange : (quadModulus220 ℓ m : ℝ)
      ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1))
    (hC : 0 ≤ C) (_hm : 0 < m) :
    ‖kummerCharSumC220 X ℓ a E ℓ‖
      ≤ (2 * (ℓ : ℝ) * (m : ℝ)) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
        + (2 * (ℓ : ℝ) * (m : ℝ)) * Real.log X
        + Real.sqrt X := by
  have hmain := norm_S_l_le220 hBV hgroup hℓ hℓ3 hX hcopE haE hL hrange
  have hLle : (quadModulus220 ℓ m : ℝ) ≤ 2 * (ℓ : ℝ) * (m : ℝ) := by
    have h := quadModulus220_le ℓ m
    have h' : ((quadModulus220 ℓ m : ℕ) : ℝ) ≤ ((2 * ℓ * m : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith [h']
  have hω : ((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
      ≤ (2 * (ℓ : ℝ) * (m : ℝ)) * Real.log X := by
    have hlognn : 0 ≤ Real.log (X : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hcard := primeFactors_card_cast_le220 (n := quadModulus220 ℓ m) (by omega)
    calc ((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
        ≤ (quadModulus220 ℓ m : ℝ) * Real.log X :=
          mul_le_mul_of_nonneg_right hcard hlognn
      _ ≤ (2 * (ℓ : ℝ) * (m : ℝ)) * Real.log X :=
          mul_le_mul_of_nonneg_right hLle hlognn
  have hXterm : (quadModulus220 ℓ m : ℝ) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
      ≤ (2 * (ℓ : ℝ) * (m : ℝ)) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
    have hlogpos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hnn : 0 ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hlogpos.le A)
    exact mul_le_mul_of_nonneg_right hLle hnn
  linarith [hmain, hω, hXterm]

/-- **Canonical quadratic stratum at level `ℓ`** (the `j = ℓ` term
of the canonical `kummerDev`, weighted by `(2ℓ)⁻¹`): -/
noncomputable def quadStratumC220 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ * ‖kummerCharSumC220 X ℓ k (Ek' ℓ k) ℓ‖

/-- **Goal 3 (`quadratic_stratum_le220`), BV form:** per level, the
canonical quadratic stratum is bounded by the BV/grouping bound
of `norm_S_l_le220`, weighted by `(2ℓ)⁻¹`. Same named inputs. -/
theorem quadratic_stratum_le220 {A : ℕ} {C : ℝ} (hBV : BVChi166 A C) {k : ℤ}
    {m : ℕ} (hgroup : QuadGrouping220 k m) {X ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hX : 2 ≤ X) (hk : k ≠ 0)
    (hcopE : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), Nat.Coprime p m)
    (hL : 1 ≤ quadModulus220 ℓ m)
    (hrange : (quadModulus220 ℓ m : ℝ)
      ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1)) :
    quadStratumC220 X ℓ k
      ≤ (2 * (ℓ : ℝ))⁻¹
        * ((quadModulus220 ℓ m : ℝ) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
          + ((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
          + Real.sqrt X) := by
  have haE : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), (k : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact k_intCast_ne_zero_of_not_mem_Ek' hℓ hk hpprime hpE
  unfold quadStratumC220
  exact mul_le_mul_of_nonneg_left
    (norm_S_l_le220 hBV hgroup hℓ hℓ3 hX hcopE haE hL hrange)
    (by positivity)

/-- **Goal 3, unconditional form:** per level, the canonical
quadratic stratum is at most `(2ℓ)⁻¹·(X/(2ℓ) + 1)` (trivial bound;
this is the form usable for a large-`ℓ` tail). -/
theorem quadStratumC220_le_trivial220 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    quadStratumC220 X ℓ k
      ≤ (2 * (ℓ : ℝ))⁻¹ * ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) := by
  unfold quadStratumC220
  exact mul_le_mul_of_nonneg_left
    (norm_kummerCharSumC220_at_l_Ek'_le220 hℓ hk) (by positivity)

/-- Weighted corollary of Goal 2: the main BV term of the
stratum, `(2ℓ)⁻¹·L·C·X/(log X)^A` with `L ≤ 2ℓ·m`, is at most
`m·C·X/(log X)^A` per level (same inputs as `norm_S_l_le220'`). -/
theorem quadStratumC220_main_le220 {A : ℕ} {C : ℝ} {X ℓ m : ℕ}
    (hℓ : 0 < ℓ) (hC : 0 ≤ C) (hX : 2 ≤ X) :
    (2 * (ℓ : ℝ))⁻¹ * ((quadModulus220 ℓ m : ℝ)
        * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A))
      ≤ (m : ℝ) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hnn : 0 ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
    div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hlogpos.le A)
  have hLle : (quadModulus220 ℓ m : ℝ) ≤ 2 * (ℓ : ℝ) * (m : ℝ) := by
    have h := quadModulus220_le ℓ m
    have h' : ((quadModulus220 ℓ m : ℕ) : ℝ) ≤ ((2 * ℓ * m : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith [h']
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  calc (2 * (ℓ : ℝ))⁻¹ * ((quadModulus220 ℓ m : ℝ)
          * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A))
      ≤ (2 * (ℓ : ℝ))⁻¹ * ((2 * (ℓ : ℝ) * (m : ℝ))
          * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hLle hnn) (by positivity)
    _ = (m : ℝ) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
        field_simp

end ProofGen.Erdos479


