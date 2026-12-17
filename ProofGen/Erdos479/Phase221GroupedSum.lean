module

public import ProofGen.Erdos479.Phase220Quadratic
public import Mathlib.Data.Nat.GCD.Prime

/-!
# Erdős Problem 479: Phase 221 — summed quadratic stratum (grouped)

Phase 220 (`norm_S_l_le220`, `quadratic_stratum_le220`) bounds each
level `ℓ` separately, and explicitly does **not** sum over `ℓ`: the
same primitive character recurs across levels. This phase supplies
the missing multiplicity-weighted grouping, in three parts.

## 1. Exact multiplicity bounds (unconditional)

For a prime level `ℓ ≥ 3` and a conductor `d`, write
`d₀ = d / gcd(d, m)` for the fixed Kronecker modulus `m` of
Phase 220.  If `d ∣ lcm(2ℓ, m)` then `d₀ ∣ 2ℓ`
(`div_gcd_dvd_of_dvd_lcm221`, by prime factorisation), and
then `(d₀ / gcd(d₀, 2)) ∣ ℓ`.  Since `ℓ` is prime, at most one level
can occur unless `d₀ ∣ 2`, in which case every level can occur
(`card_filter_dvd_two_mul_le221` is the special case `m = 2` form
`d ∣ 2ℓ`; `card_filter_dvd_quadModulus_le221` is the lcm form).

Weighted version: with `weight221 ℓ = (2ℓ)⁻¹·φ(2ℓ)⁻¹` (the weight
inherited from AP orthogonality at modulus `2ℓ`, Phase 174) and
`multWeight221 m X d = Σ_{ℓ ∈ levelRange169 X, d ∣ lcm(2ℓ,m)} weight221 ℓ`,
we prove `φ(d) · multWeight221 m X d ≤ m/2`
(`totient_mul_multWeight_le221`).  The two cases are:
`d₀ ≤ 2` — all levels contribute, but `Σ_ℓ (2ℓ(ℓ-1))⁻¹ ≤ 1/4` by
telescoping and `φ(d) ≤ 2m`; and `d₀ > 2` — at most one prime level
contributes, with weight `≤ (2ℓ(ℓ-1))⁻¹` and `φ(d) ≤ 2ℓm`.

A harmonic bound `Σ_{ℓ ∈ levelRange} (2ℓ)⁻¹ ≤ (1 + log X)/2`
(`sum_inv_two_mul_range_le221`) is proved unconditionally as well
(comparison with `log(n+1) - log n`).

## 2. Refined grouped per-level bound (named input)

`QuadGrouped221 a m` (named, **not proved**) is the Phase 220
`QuadGrouping220` bound with the conductor grouping of Phase 174
retained: the inner sum is
`φ(2ℓ)⁻¹ · Σ_{2 ≤ d ∣ lcm(2ℓ,m)} Σ_{ψ prim. mod d} ‖ψ(X,ψ)‖`
(the `d = 1` principal component is absent for a nontrivial
Kronecker character), plus the `ω(L)·log X` lift correction and the
`√X` π↔ψ term.  Phase 220's `QuadGrouping220` majorises this inner
sum by the cruder `L · primAbsSum166 L X`; the retained grouping is
exactly what makes the sum over `ℓ` converge (weights
`(2ℓ)⁻¹φ(2ℓ)⁻¹` instead of `1` per level).

The literal unweighted form is also proved:
`#{ℓ ∈ levelRange169 X : d ∣ 2ℓ} ≤ 1 + X/d` as reals
(`card_filter_dvd_two_mul_le_add221`; for odd `d > 1` the count is
in fact `≤ 1`, `card_filter_dvd_two_mul_le_one_of_odd221`).

## 3. Summed bound (`quadratic_stratum_summed221`, Tier B)

Under `QuadGrouped221 k m` and `BVChi166 A C` (with `0 ≤ C`), split
at the BV-range cut `T = bvCut221 X A m`
(`2Tm ≤ ⌊√X/(log X)^(A+1)⌋₊`): small levels `ℓ ≤ T` use the grouped
bound and the regrouping (`mainSum221_le`), large levels `ℓ > T`
use the unconditional trivial bound:

`Σ quadStratumC220 ≤ (m/2)·C·X/(log X)^A`
`  + ((m+2)·log X + √X)·(1+log X)/2` (small tail)
`  + (X·(2(T+1))⁻¹ + 1)·(1+log X)/2` (large tail).

The main term has **exactly exponent `A`** (no `log X` loss): the
multiplicity bound `φ(d)·W_d ≤ m/2` absorbs the repetition of each
primitive character across levels, at cost `m/2` — so no
`Σ_m multiplicity/φ(m)` log factor appears.  The pure form
`quadratic_stratum_summed221_pure` (under the explicit absorption
hypothesis `smalltail + largetail ≤ X/(log X)^A`) reads
`Σ ≤ ((m/2)·C + 1)·X/(log X)^A`.  By contrast, summing Phase 220's
per-level bound naively (without retaining the grouping) loses a
`(levelRange169 X).card ≈ 2√X log X` factor — useless for the
`O(X/(log X)²)` target.

Erdős 479 remains open; no infinitude is claimed.  `BVChi166` and
`QuadGrouped221` are named inputs, not proved here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Elementary multiplicity ingredients -/

/-- `φ(2ℓ) = ℓ - 1` for an odd prime level `ℓ ≥ 3`. -/
theorem totient_two_mul_prime221 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    (2 * ℓ).totient = ℓ - 1 := by
  have hcop : Nat.Coprime 2 ℓ :=
    (Nat.coprime_primes Nat.prime_two hℓ).mpr (by omega)
  rw [Nat.totient_mul hcop, Nat.totient_prime hℓ,
    Nat.totient_prime Nat.prime_two]
  simp

/-- The per-level AP-orthogonality weight `(2ℓ)⁻¹ · φ(2ℓ)⁻¹`. -/
noncomputable def weight221 (ℓ : ℕ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ * (((2 * ℓ).totient : ℕ) : ℝ)⁻¹

theorem weight221_nonneg (ℓ : ℕ) : 0 ≤ weight221 ℓ := by
  unfold weight221
  positivity

/-- For a prime level `ℓ ≥ 3`, `weight221 ℓ = (2ℓ(ℓ-1))⁻¹`
in telescoping form `(1/2)·((ℓ-1)⁻¹ - ℓ⁻¹)`. -/
theorem weight221_eq221 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    weight221 ℓ = (1 / 2) * (((ℓ : ℝ) - 1)⁻¹ - (ℓ : ℝ)⁻¹) := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hℓ1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]
    simp
  have hne1 : ((ℓ : ℝ) - 1) ≠ 0 := by
    have h3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    linarith
  have hne2 : (ℓ : ℝ) ≠ 0 := hℓR.ne'
  unfold weight221
  rw [totient_two_mul_prime221 hℓ hℓ3, hℓ1]
  field_simp
  ring

/-- **Key divisibility (lcm form):** if `d ∣ lcm(a, m)` then
`d / gcd(d, m) ∣ a`.  By prime factorisation: at each prime,
`v(d) - min(v(d), v(m)) ≤ max(v(a), v(m)) - min(v(d), v(m)) ≤ v(a)`. -/
theorem div_gcd_dvd_of_dvd_lcm221 {d a m : ℕ} (hd : d ≠ 0) (ha : a ≠ 0)
    (hm : m ≠ 0) (h : d ∣ Nat.lcm a m) : d / Nat.gcd d m ∣ a := by
  have hgcd : Nat.gcd d m ∣ d := Nat.gcd_dvd_left d m
  have hd0 : d / Nat.gcd d m ≠ 0 :=
    Nat.div_pos (Nat.gcd_le_left m (Nat.pos_of_ne_zero hd))
      (Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hd)) |>.ne'
  apply (Nat.factorization_le_iff_dvd hd0 ha).mp
  intro p
  have hle : d.factorization ≤ (Nat.lcm a m).factorization :=
    (Nat.factorization_le_iff_dvd hd (Nat.lcm_ne_zero ha hm)).mpr h
  have hp_lcm : d.factorization p
      ≤ max (a.factorization p) (m.factorization p) := by
    have hp := hle p
    simpa [Nat.factorization_lcm ha hm] using hp
  have hp_div : (d / Nat.gcd d m).factorization p
      = d.factorization p - min (d.factorization p) (m.factorization p) := by
    simp [Nat.factorization_div hgcd, Nat.factorization_gcd hd hm]
  rw [hp_div]
  omega

/-- **Key divisibility (product form):** if `d ∣ 2ℓ` then
`(d / gcd(d, 2)) ∣ ℓ`.  Via `Nat.Coprime.dvd_of_dvd_mul_left` applied
to the coprime pair `(d/gcd(d,2), 2/gcd(d,2))`. -/
theorem div_gcd_dvd_of_dvd_mul_two221 {d ℓ : ℕ} (hd : d ≠ 0)
    (h : d ∣ 2 * ℓ) : d / Nat.gcd d 2 ∣ ℓ := by
  have hgpos : 0 < Nat.gcd d 2 := Nat.gcd_pos_of_pos_left 2 (Nat.pos_of_ne_zero hd)
  have hg2 : Nat.gcd d 2 ∣ 2 := Nat.gcd_dvd_right d 2
  have hcop : Nat.Coprime (d / Nat.gcd d 2) (2 / Nat.gcd d 2) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  have hdeq : d = Nat.gcd d 2 * (d / Nat.gcd d 2) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left d 2)).symm
  have h2eq : 2 = Nat.gcd d 2 * (2 / Nat.gcd d 2) :=
    (Nat.mul_div_cancel' hg2).symm
  have hdvd : d / Nat.gcd d 2 ∣ (2 / Nat.gcd d 2) * ℓ := by
    apply (Nat.mul_dvd_mul_iff_left hgpos).mp
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d 2)]
    have heq2 : Nat.gcd d 2 * ((2 / Nat.gcd d 2) * ℓ) = 2 * ℓ := by
      rw [← mul_assoc, Nat.mul_div_cancel' hg2]
    rw [heq2]
    exact h
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd

/-- Telescope bound: over any finset of levels `3 ≤ ℓ ≤ X`,
`Σ weight221 ℓ ≤ 1/4` (for prime levels; the weight identity needs
primality). -/
theorem sum_weight_le_quarter221 {X : ℕ} (hX : 2 ≤ X) (s : Finset ℕ)
    (hs : ∀ ℓ ∈ s, 3 ≤ ℓ ∧ ℓ ≤ X ∧ ℓ.Prime) :
    ∑ ℓ ∈ s, weight221 ℓ ≤ 1 / 4 := by
  have hterm : ∀ ℓ ∈ s, weight221 ℓ =
      (1 / 2) * (((ℓ : ℝ) - 1)⁻¹ - (ℓ : ℝ)⁻¹) := by
    intro ℓ hℓ
    obtain ⟨h3, -, hp⟩ := hs ℓ hℓ
    exact weight221_eq221 hp h3
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn (fun ℓ : ℕ => ℓ - 1) s := by
    intro a ha b hb hab
    have ha3 : 3 ≤ a := (hs a ha).1
    have hb3 : 3 ≤ b := (hs b hb).1
    dsimp only at hab
    omega
  have himage_sub : s.image (fun ℓ : ℕ => ℓ - 1) ⊆ Finset.Ico 2 X := by
    intro n hn
    obtain ⟨ℓ, hℓs, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨h3, hℓX, -⟩ := hs ℓ hℓs
    simp only [Finset.mem_Ico]
    omega
  have hsum_image : (∑ n ∈ s.image (fun ℓ : ℕ => ℓ - 1),
        (1 / 2) * ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹))
      = ∑ ℓ ∈ s, (1 / 2) * (((ℓ : ℝ) - 1)⁻¹ - (ℓ : ℝ)⁻¹) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    obtain ⟨h3, -, -⟩ := hs ℓ hℓ
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]; simp
    rw [hcast]
    have hℓR : ((ℓ : ℝ) - 1) + 1 = (ℓ : ℝ) := by ring
    rw [hℓR]
  have hnn : ∀ n ∈ Finset.Ico 2 X, n ∉ s.image (fun ℓ : ℕ => ℓ - 1) →
      0 ≤ (1 / 2) * ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) := by
    intro n hn _
    simp only [Finset.mem_Ico] at hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hle : ((n : ℝ) + 1)⁻¹ ≤ (n : ℝ)⁻¹ :=
      inv_anti₀ hnR (by linarith)
    have : (0 : ℝ) ≤ (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ := by linarith
    positivity
  calc (∑ ℓ ∈ s, (1 / 2) * (((ℓ : ℝ) - 1)⁻¹ - (ℓ : ℝ)⁻¹))
      = ∑ n ∈ s.image (fun ℓ : ℕ => ℓ - 1),
          (1 / 2) * ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) := hsum_image.symm
    _ ≤ ∑ n ∈ Finset.Ico 2 X, (1 / 2) * ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg himage_sub hnn
    _ = (1 / 2) * ((2 : ℝ)⁻¹ - (X : ℝ)⁻¹) := by
        have hcongr : ∀ n ∈ Finset.Ico 2 X,
            (1 / 2) * ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹)
              = (-(1 / 2) * (((n + 1 : ℕ) : ℝ))⁻¹) - (-(1 / 2) * ((n : ℝ))⁻¹) := by
          intro n _
          push_cast
          ring
        rw [Finset.sum_congr rfl hcongr,
          Finset.sum_Ico_sub (fun n : ℕ => -(1 / 2) * ((n : ℝ)⁻¹)) hX]
        push_cast
        ring
    _ ≤ 1 / 4 := by
        have hXnn : (0 : ℝ) ≤ ((X : ℝ))⁻¹ := by positivity
        norm_num
        linarith

/-- `1/(n+1) ≤ log(n+1) - log n` for `n ≥ 1`, from
`Real.log_le_sub_one_of_pos` at `n/(n+1)`. -/
theorem inv_succ_le_log_sub221 {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpos : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div hnR.ne' (by positivity : ((n : ℝ) + 1) ≠ 0)] at h
  have heq : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(((n : ℝ) + 1)⁻¹) := by
    field_simp
    ring
  rw [heq] at h
  linarith

/-- Harmonic bound: `Σ_{n=1}^{X} 1/n ≤ 1 + log X`. -/
theorem sum_inv_Icc_le221 {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, ((n : ℝ))⁻¹ ≤ 1 + Real.log (X : ℝ) := by
  have h2 : ∑ n ∈ Finset.Icc 2 X, ((n : ℝ))⁻¹ ≤ Real.log (X : ℝ) := by
    have himg_eq : (Finset.Icc 2 X).image (fun ℓ : ℕ => ℓ - 1) = Finset.Ico 1 X := by
      ext n
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨ℓ, ⟨h2ℓ, hℓX⟩, rfl⟩
        omega
      · intro hn
        exact ⟨n + 1, ⟨by omega, by omega⟩, by omega⟩
    have hinj : Set.InjOn (fun ℓ : ℕ => ℓ - 1) (Finset.Icc 2 X) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    calc (∑ n ∈ Finset.Icc 2 X, ((n : ℝ))⁻¹)
        = ∑ k ∈ Finset.Ico 1 X, ((k : ℝ) + 1)⁻¹ := by
          rw [← himg_eq, Finset.sum_image hinj]
          apply Finset.sum_congr rfl
          intro ℓ hℓ
          simp only [Finset.mem_Icc] at hℓ
          have hcast : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]; simp
          rw [hcast]
      _ ≤ ∑ k ∈ Finset.Ico 1 X, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_Ico] at hk
          exact inv_succ_le_log_sub221 hk.1
      _ = Real.log (X : ℝ) := by
          have hcongr : ∀ k ∈ Finset.Ico 1 X,
              Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)
                = Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ) := by
            intro k _
            rw [Nat.cast_add, Nat.cast_one]
          rw [Finset.sum_congr rfl hcongr,
            Finset.sum_Ico_sub (fun n : ℕ => Real.log (n : ℝ)) hX]
          simp
  have hsplit : Finset.Icc 1 X = insert 1 (Finset.Icc 2 X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_one, inv_one]
  linarith

/-- Harmonic bound over the level range:
`Σ_{ℓ ∈ levelRange169 X} (2ℓ)⁻¹ ≤ (1 + log X)/2`. -/
theorem sum_inv_two_mul_range_le221 {X : ℕ} (hX : 1 ≤ X) :
    ∑ ℓ ∈ levelRange169 X, (2 * (ℓ : ℝ))⁻¹ ≤ (1 + Real.log (X : ℝ)) / 2 := by
  have hsub : levelRange169 X ⊆ Finset.Icc 1 X := by
    intro ℓ hℓ
    obtain ⟨h3, hℓX, -, -⟩ := mem_levelRange169.mp hℓ
    exact Finset.mem_Icc.mpr ⟨by omega, hℓX⟩
  have hterm : ∀ ℓ ∈ levelRange169 X, (2 * (ℓ : ℝ))⁻¹ = (1 / 2) * ((ℓ : ℝ))⁻¹ := by
    intro ℓ hℓ
    obtain ⟨h3, -, -, -⟩ := mem_levelRange169.mp hℓ
    have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hle : (∑ ℓ ∈ levelRange169 X, ((ℓ : ℝ))⁻¹)
      ≤ ∑ n ∈ Finset.Icc 1 X, ((n : ℝ))⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
  have h := sum_inv_Icc_le221 hX
  linarith

/-! ## 2. The weighted multiplicity bound -/

/-- Weighted multiplicity of conductor `d` at Kronecker modulus `m`:
`Σ_{ℓ ∈ levelRange169 X, d ∣ lcm(2ℓ,m)} (2ℓ)⁻¹φ(2ℓ)⁻¹`. -/
noncomputable def multWeight221 (m X d : ℕ) : ℝ :=
  ∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => d ∣ quadModulus220 ℓ m), weight221 ℓ

theorem multWeight221_nonneg (m X d : ℕ) : 0 ≤ multWeight221 m X d :=
  Finset.sum_nonneg fun ℓ _ => weight221_nonneg ℓ

/-- **Weighted multiplicity bound (unconditional):**
`φ(d) · multWeight221 m X d ≤ m/2` for `0 < m`, `0 < d`, `2 ≤ X`.
Case `d₀ = d/gcd(d,m) ≤ 2` (i.e. `(d₀/gcd(d₀,2)) = 1`): all levels
may contribute, bounded by the telescoping sum `1/4`, and
`φ(d) ≤ d ≤ 2m`.  Case `d₀ > 2`: the reduced divisor
`e = d₀/gcd(d₀,2) ≥ 2` divides the prime level `ℓ`, so at most one
level contributes, with `d ≤ m·d₀ ≤ 2ℓm` and weight
`(2ℓ(ℓ-1))⁻¹`, giving `φ(d)·W ≤ m/(ℓ-1) ≤ m/2`. -/
theorem totient_mul_multWeight_le221 {m X d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hX : 2 ≤ X) : (d.totient : ℝ) * multWeight221 m X d ≤ (m : ℝ) / 2 := by
  classical
  set g : ℕ := Nat.gcd d m with hgdef
  set d0 : ℕ := d / g with hd0def
  set e : ℕ := d0 / Nat.gcd d0 2 with hedef
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right d hm
  have hd0pos : 0 < d0 :=
    Nat.div_pos (Nat.gcd_le_left m hd) hgpos
  have heq_d : d = g * d0 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
  have hmem_d0 : ∀ ℓ ∈ (levelRange169 X).filter (fun ℓ => d ∣ quadModulus220 ℓ m),
      d0 ∣ 2 * ℓ := by
    intro ℓ hℓ
    obtain ⟨hℓrange, hdvd⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hℓ3, -, -, -⟩ := mem_levelRange169.mp hℓrange
    have h := div_gcd_dvd_of_dvd_lcm221 (a := 2 * ℓ) (m := m)
      hd.ne' (by omega) hm.ne' (by simpa [quadModulus220] using hdvd)
    exact h
  have hmem_e : ∀ ℓ ∈ (levelRange169 X).filter (fun ℓ => d ∣ quadModulus220 ℓ m),
      e ∣ ℓ := by
    intro ℓ hℓ
    exact div_gcd_dvd_of_dvd_mul_two221 hd0pos.ne' (hmem_d0 ℓ hℓ)
  have hφle : (d.totient : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.totient_le d
  by_cases he1 : e = 1
  · -- Case `e = 1`: then `d0 = gcd(d0,2) ≤ 2`.
    have hd0le : d0 ≤ 2 := by
      have hgcd2 : Nat.gcd d0 2 ∣ 2 := Nat.gcd_dvd_right d0 2
      have hgcd_pos : 0 < Nat.gcd d0 2 :=
        Nat.gcd_pos_of_pos_left 2 hd0pos
      have hd0eq : d0 = Nat.gcd d0 2 * e :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 2)).symm
      rw [he1, mul_one] at hd0eq
      have hle := Nat.le_of_dvd (by norm_num) hgcd2
      omega
    have hW : multWeight221 m X d ≤ 1 / 4 := by
      unfold multWeight221
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun ℓ _ _ => weight221_nonneg ℓ)).trans ?_
      apply sum_weight_le_quarter221 hX
      intro ℓ hℓ
      obtain ⟨h3, hℓX, hp, -⟩ := mem_levelRange169.mp hℓ
      exact ⟨h3, hℓX, hp⟩
    have hdle : (d : ℝ) ≤ 2 * (m : ℝ) := by
      have h1 : d ≤ 2 * m := by
        rw [heq_d]
        have hg_le : g ≤ m := Nat.gcd_le_right d hm
        calc g * d0 ≤ m * 2 := Nat.mul_le_mul hg_le hd0le
          _ = 2 * m := by ring
      exact_mod_cast h1
    have hmnn : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
    calc (d.totient : ℝ) * multWeight221 m X d
        ≤ (2 * (m : ℝ)) * (1 / 4) :=
          mul_le_mul (hφle.trans hdle) hW (multWeight221_nonneg m X d)
            (by positivity)
      _ = (m : ℝ) / 2 := by ring
  · -- Case `e ≥ 2`: at most one contributing level, and it equals `e`.
    have he2 : 2 ≤ e := by
      have hepos : 0 < e :=
        Nat.div_pos (Nat.gcd_le_left 2 hd0pos)
          (Nat.gcd_pos_of_pos_left 2 hd0pos)
      omega
    set F : Finset ℕ := (levelRange169 X).filter
      (fun ℓ => d ∣ quadModulus220 ℓ m) with hFdef
    have hFsub : F ⊆ {e} := by
      intro ℓ hℓ
      have hℓrange := (Finset.mem_filter.mp hℓ).1
      obtain ⟨-, -, hp, -⟩ := mem_levelRange169.mp hℓrange
      have hedvd := hmem_e ℓ hℓ
      rcases (Nat.dvd_prime hp).mp hedvd with h | h
      · omega
      · exact Finset.mem_singleton.mpr h.symm
    by_cases hFempty : F = ∅
    · have : multWeight221 m X d = 0 := by
        unfold multWeight221
        rw [← hFdef, hFempty]
        simp
      rw [this, mul_zero]
      positivity
    · obtain ⟨ℓ₀, hℓ₀F⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
      have hℓ₀range := (Finset.mem_filter.mp hℓ₀F).1
      obtain ⟨hℓ₀3, -, hℓ₀p, -⟩ := mem_levelRange169.mp hℓ₀range
      have hℓ₀eq : ℓ₀ = e := Finset.mem_singleton.mp (hFsub hℓ₀F)
      have hW : multWeight221 m X d ≤ weight221 ℓ₀ := by
        unfold multWeight221
        calc (∑ ℓ ∈ F, weight221 ℓ)
            ≤ ∑ ℓ ∈ ({e} : Finset ℕ), weight221 ℓ :=
              Finset.sum_le_sum_of_subset_of_nonneg hFsub
                (fun ℓ _ _ => weight221_nonneg ℓ)
          _ = weight221 ℓ₀ := by rw [Finset.sum_singleton, hℓ₀eq]
      have hd0le : d0 ≤ 2 * ℓ₀ :=
        Nat.le_of_dvd (by omega) (hmem_d0 ℓ₀ hℓ₀F)
      have hφle2 : (d.totient : ℝ) ≤ (m : ℝ) * (2 * (ℓ₀ : ℝ)) := by
        have h1 : d ≤ m * (2 * ℓ₀) := by
          rw [heq_d]
          have hg_le : g ≤ m := Nat.gcd_le_right d hm
          exact Nat.mul_le_mul hg_le hd0le
        have h2 : (d : ℝ) ≤ ((m * (2 * ℓ₀) : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        exact hφle.trans h2
      have hℓ₀R : (0 : ℝ) < (ℓ₀ : ℝ) := by exact_mod_cast hℓ₀p.pos
      rw [weight221_eq221 hℓ₀p hℓ₀3] at hW
      have hφnn : (0 : ℝ) ≤ (d.totient : ℝ) := by positivity
      have hmain : (d.totient : ℝ) * multWeight221 m X d
          ≤ ((m : ℝ) * (2 * (ℓ₀ : ℝ)))
            * ((1 / 2) * (((ℓ₀ : ℝ) - 1)⁻¹ - (ℓ₀ : ℝ)⁻¹)) :=
        mul_le_mul hφle2 hW (multWeight221_nonneg m X d) (by positivity)
      have hℓ₀1 : (2 : ℝ) ≤ (ℓ₀ : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast hℓ₀3
        linarith
      have hmnn : (0 : ℝ) ≤ (m : ℝ) := by positivity
      refine hmain.trans ?_
      have heq2 : ((m : ℝ) * (2 * (ℓ₀ : ℝ)))
            * ((1 / 2) * (((ℓ₀ : ℝ) - 1)⁻¹ - (ℓ₀ : ℝ)⁻¹))
          = (m : ℝ) * ((ℓ₀ : ℝ) - 1)⁻¹ := by
        field_simp
        ring
      rw [heq2]
      have hle2 : (m : ℝ) * ((ℓ₀ : ℝ) - 1)⁻¹ ≤ (m : ℝ) / 2 := by
        rw [mul_inv_le_iff₀ (by linarith : (0 : ℝ) < (ℓ₀ : ℝ) - 1)]
        · have h2 : (m : ℝ) ≤ (m : ℝ) / 2 * ((ℓ₀ : ℝ) - 1) := by
            have hge : (m : ℝ) / 2 * 2 ≤ (m : ℝ) / 2 * ((ℓ₀ : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hℓ₀1 (by positivity)
            linarith
          exact h2
      exact hle2

/-- **Unweighted multiplicity (product form, exact):** for `0 < d`
with `¬ d ∣ 2`, at most one prime level `ℓ ∈ levelRange169 X`
satisfies `d ∣ 2ℓ`.  (If `d ∣ 2` every level may occur.) -/
theorem card_filter_dvd_two_mul_le221 {X d : ℕ} (hd : 0 < d) (hnd : ¬ d ∣ 2) :
    ((levelRange169 X).filter (fun ℓ => d ∣ 2 * ℓ)).card ≤ 1 := by
  classical
  set e : ℕ := d / Nat.gcd d 2 with hedef
  have he1 : e ≠ 1 := by
    intro he
    apply hnd
    have hdeq : d = Nat.gcd d 2 * e :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left d 2)).symm
    rw [he, mul_one] at hdeq
    rw [hdeq]
    exact Nat.gcd_dvd_right d 2
  have hsub : (levelRange169 X).filter (fun ℓ => d ∣ 2 * ℓ) ⊆ {e} := by
    intro ℓ hℓ
    obtain ⟨hℓrange, hdvd⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨-, -, hp, -⟩ := mem_levelRange169.mp hℓrange
    have hedvd : e ∣ ℓ := div_gcd_dvd_of_dvd_mul_two221 hd.ne' hdvd
    rcases (Nat.dvd_prime hp).mp hedvd with h | h
    · exact absurd h he1
    · exact Finset.mem_singleton.mpr h.symm
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Unweighted multiplicity (lcm form, exact):** for `0 < m`,
`0 < d`, if `d / gcd(d, m) ∤ 2` then at most one prime level
`ℓ ∈ levelRange169 X` satisfies `d ∣ lcm(2ℓ, m)`. -/
theorem card_filter_dvd_quadModulus_le221 {m X d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hnd : ¬ (d / Nat.gcd d m) ∣ 2) :
    ((levelRange169 X).filter (fun ℓ => d ∣ quadModulus220 ℓ m)).card ≤ 1 := by
  classical
  set d0 : ℕ := d / Nat.gcd d m with hd0def
  set e : ℕ := d0 / Nat.gcd d0 2 with hedef
  have hd0pos : 0 < d0 :=
    Nat.div_pos (Nat.gcd_le_left m hd) (Nat.gcd_pos_of_pos_right d hm)
  have he1 : e ≠ 1 := by
    intro he
    apply hnd
    have hd0eq : d0 = Nat.gcd d0 2 * e :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 2)).symm
    rw [he, mul_one] at hd0eq
    rw [hd0def] at hd0eq
    have : d0 = Nat.gcd d0 2 := hd0eq
    rw [this]
    exact Nat.gcd_dvd_right d0 2
  have hsub : (levelRange169 X).filter (fun ℓ => d ∣ quadModulus220 ℓ m) ⊆ {e} := by
    intro ℓ hℓ
    obtain ⟨hℓrange, hdvd⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hℓ3, -, hp, -⟩ := mem_levelRange169.mp hℓrange
    have hd0dvd : d0 ∣ 2 * ℓ :=
      div_gcd_dvd_of_dvd_lcm221 hd.ne' (by omega) hm.ne'
        (by simpa [quadModulus220] using hdvd)
    have hedvd : e ∣ ℓ := div_gcd_dvd_of_dvd_mul_two221 hd0pos.ne' hd0dvd
    rcases (Nat.dvd_prime hp).mp hedvd with h | h
    · exact absurd h he1
    · exact Finset.mem_singleton.mpr h.symm
  exact (Finset.card_le_card hsub).trans (by simp)

/-- `ω(lcm(2ℓ, m)) ≤ ω(m) + 2` for prime `ℓ`, `0 < m`: prime
divisors of the lcm divide `2ℓ` (so are `2` or `ℓ`) or `m`. -/
theorem primeFactors_card_quadModulus_le221 {ℓ m : ℕ} (hℓ : ℓ.Prime)
    (hm : 0 < m) :
    (quadModulus220 ℓ m).primeFactors.card ≤ m.primeFactors.card + 2 := by
  have hsub : (quadModulus220 ℓ m).primeFactors ⊆
      insert 2 (insert ℓ m.primeFactors) := by
    intro p hp
    obtain ⟨hpp, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    unfold quadModulus220 at hpdvd
    rcases (Nat.Prime.dvd_lcm hpp).mp hpdvd with h | h
    · rcases (Nat.Prime.dvd_mul hpp).mp h with h2 | hℓ'
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2
        simp [hp2]
      · have hpe : p = ℓ := (Nat.prime_dvd_prime_iff_eq hpp hℓ).mp hℓ'
        simp [hpe]
    · have hmemp : p ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, h, hm.ne'⟩
      simp [hmemp]
  calc (quadModulus220 ℓ m).primeFactors.card
      ≤ (insert 2 (insert ℓ m.primeFactors)).card := Finset.card_le_card hsub
    _ ≤ m.primeFactors.card + 2 := by
        refine (Finset.card_insert_le 2 _).trans ?_
        have h := Finset.card_insert_le ℓ m.primeFactors
        omega

/-- Real form: `(ω(lcm(2ℓ,m)) : ℝ) ≤ m + 2`. -/
theorem primeFactors_card_quadModulus_cast_le221 {ℓ m : ℕ} (hℓ : ℓ.Prime)
    (hm : 0 < m) :
    (((quadModulus220 ℓ m).primeFactors.card : ℕ) : ℝ) ≤ (m : ℝ) + 2 := by
  have h1 := primeFactors_card_quadModulus_le221 hℓ hm
  have h2 := primeFactors_card_cast_le220 hm
  have h1R : (((quadModulus220 ℓ m).primeFactors.card : ℕ) : ℝ)
      ≤ ((m.primeFactors.card + 2 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h1R
  linarith

/-! ## 2. Literal multiplicity bound `#{ℓ : d ∣ 2ℓ} ≤ 1 + X/d` -/

/-- **Literal multiplicity bound (unconditional, real form):** for
`0 < d`, `#{ℓ ∈ levelRange169 X : d ∣ 2ℓ} ≤ 1 + X/d` (as reals).
Exact case analysis: if `¬ d ∣ 2` at most one prime level occurs
(`card_filter_dvd_two_mul_le221`); if `d = 1` the count is `≤ X`;
if `d = 2` every level occurs but the levels are odd, and
`ℓ ↦ ℓ/2` injects them into `Icc 1 (X/2)`, giving `≤ X/2`. -/
theorem card_filter_dvd_two_mul_le_add221 {X d : ℕ} (hd : 0 < d) :
    (((levelRange169 X).filter (fun ℓ => d ∣ 2 * ℓ)).card : ℝ)
      ≤ 1 + (X : ℝ) / (d : ℝ) := by
  classical
  by_cases hnd : ¬ d ∣ 2
  · have hcard : (((levelRange169 X).filter
        (fun ℓ => d ∣ 2 * ℓ)).card : ℝ) ≤ 1 := by
      exact_mod_cast card_filter_dvd_two_mul_le221 hd hnd
    have hnn : 0 ≤ (X : ℝ) / (d : ℝ) := by positivity
    linarith
  · push Not at hnd
    rcases (Nat.dvd_prime Nat.prime_two).mp hnd with hd1 | hd2
    · subst hd1
      simp only [Nat.cast_one, div_one]
      have hcard_nat : ((levelRange169 X).filter
          (fun ℓ => 1 ∣ 2 * ℓ)).card ≤ X := by
        refine (Finset.card_filter_le _ _).trans ?_
        have hsub : levelRange169 X ⊆ Finset.Icc 3 X := by
          intro ℓ hℓ
          obtain ⟨h3, hℓX, -, -⟩ := mem_levelRange169.mp hℓ
          exact Finset.mem_Icc.mpr ⟨h3, hℓX⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Nat.card_Icc]
        omega
      have hR : (((levelRange169 X).filter
          (fun ℓ => 1 ∣ 2 * ℓ)).card : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast hcard_nat
      linarith
    · subst hd2
      have hcard_nat : ((levelRange169 X).filter
          (fun ℓ => 2 ∣ 2 * ℓ)).card ≤ X / 2 := by
        have hmaps : Set.MapsTo (fun ℓ : ℕ => ℓ / 2)
            (((levelRange169 X).filter (fun ℓ => 2 ∣ 2 * ℓ)) : Set ℕ)
            ((Finset.Icc 1 (X / 2)) : Set ℕ) := by
          intro ℓ hℓcoe
          have hℓ := Finset.mem_coe.mp hℓcoe
          obtain ⟨hℓrange, -⟩ := Finset.mem_filter.mp hℓ
          obtain ⟨h3, hℓX, hp, -⟩ := mem_levelRange169.mp hℓrange
          obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
          have hdiv : ℓ / 2 = k := by omega
          refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
          · show 1 ≤ ℓ / 2; omega
          · exact Nat.div_le_div_right hℓX
        have hinj : Set.InjOn (fun ℓ : ℕ => ℓ / 2)
            (((levelRange169 X).filter (fun ℓ => 2 ∣ 2 * ℓ)) : Set ℕ) := by
          intro a ha b hb hab
          have ha' := Finset.mem_coe.mp ha
          have hb' := Finset.mem_coe.mp hb
          obtain ⟨harange, -⟩ := Finset.mem_filter.mp ha'
          obtain ⟨hbrange, -⟩ := Finset.mem_filter.mp hb'
          obtain ⟨ha3, -, hap, -⟩ := mem_levelRange169.mp harange
          obtain ⟨hb3, -, hbp, -⟩ := mem_levelRange169.mp hbrange
          obtain ⟨α, hα⟩ := hap.odd_of_ne_two (by omega)
          obtain ⟨β, hβ⟩ := hbp.odd_of_ne_two (by omega)
          have ha2 : a / 2 = α := by omega
          have hb2 : b / 2 = β := by omega
          dsimp only at hab
          omega
        calc ((levelRange169 X).filter (fun ℓ => 2 ∣ 2 * ℓ)).card
            ≤ (Finset.Icc 1 (X / 2)).card :=
              Finset.card_le_card_of_injOn (fun ℓ : ℕ => ℓ / 2) hmaps hinj
          _ = X / 2 := by rw [Nat.card_Icc]; omega
      have hR1 : (((levelRange169 X).filter
          (fun ℓ => 2 ∣ 2 * ℓ)).card : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      have hR2 : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := Nat.cast_div_le
      have h2R : (((2 : ℕ)) : ℝ) = 2 := by norm_num
      rw [h2R]
      linarith

/-- Odd conductor `d > 1`: at most one prime level has `d ∣ 2ℓ`
(since `gcd(d,2) = 1`, so `d ∣ ℓ`, forcing `ℓ = d`). -/
theorem card_filter_dvd_two_mul_le_one_of_odd221 {X d : ℕ}
    (hodd : Odd d) (hd1 : 1 < d) :
    ((levelRange169 X).filter (fun ℓ => d ∣ 2 * ℓ)).card ≤ 1 := by
  have hdpos : 0 < d := by omega
  refine card_filter_dvd_two_mul_le221 hdpos ?_
  intro hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
  · omega
  · subst h
    obtain ⟨k, hk⟩ := hodd
    omega

/-- Odd conductor, real form: `#{ℓ : d ∣ 2ℓ} ≤ 1 + X/d`. -/
theorem card_filter_dvd_two_mul_odd_le_add221 {X d : ℕ} (hodd : Odd d) :
    (((levelRange169 X).filter (fun ℓ => d ∣ 2 * ℓ)).card : ℝ)
      ≤ 1 + (X : ℝ) / (d : ℝ) := by
  obtain ⟨k, hk⟩ := hodd
  exact card_filter_dvd_two_mul_le_add221 (by omega)

/-! ## 3. Retained conductor grouping (named input) and per-level bound -/

/-- Sum of `‖ψ(X,ψ)‖` over primitive characters mod `d`. -/
noncomputable def primNormSum221 (X d : ℕ) : ℝ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
    ‖psiChi X ψ‖

theorem primNormSum221_nonneg (X d : ℕ) : 0 ≤ primNormSum221 X d :=
  Finset.sum_nonneg fun _ψ _ => norm_nonneg _

/-- **Named retained grouping (not proved):** Phase 220's
`QuadGrouping220` with the conductor grouping of Phase 174 retained:
the inner sum is `φ(2ℓ)⁻¹ Σ_{2 ≤ d ∣ lcm(2ℓ,m)} Σ^* ‖ψ(X,ψ)‖`,
plus the `ω(L)·log X` lift correction and the `√X` π↔ψ term.
This is strictly stronger than `QuadGrouping220` (which majorises
the inner sum by `L·primAbsSum166 L X`); retaining the
`φ(2ℓ)⁻¹` weight is exactly what makes the sum over `ℓ` converge
under the multiplicity bound `φ(d)·W_d ≤ m/2`. -/
def QuadGrouped221 (a : ℤ) (m : ℕ) : Prop :=
  ∀ (X ℓ : ℕ) (E : Finset ℕ), ℓ.Prime → 3 ≤ ℓ →
    (∀ p ∈ apFinset169 X ℓ E, Nat.Coprime p m) →
    (∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) →
    ‖quadSum220 X ℓ a E‖
      ≤ (((2 * ℓ).totient : ℝ))⁻¹
          * (∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
              primNormSum221 X d)
        + ((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
        + Real.sqrt X

/-- **Anchoring:** `QuadGrouped221` (for `0 < m`) implies Phase 220's
`QuadGrouping220`: the retained inner sum is majorised by
`L·primAbsSum166 L X` since `φ(2ℓ)⁻¹ ≤ 1` and `φ(d) ≤ d ≤ L` for
`d ∣ L`.  So the grouped input is a refinement (strengthening) of
the Phase 220 input, not an unrelated assumption. -/
theorem quadGrouping220_of_quadGrouped221 {a : ℤ} {m : ℕ} (hm : 0 < m)
    (h : QuadGrouped221 a m) : QuadGrouping220 a m := by
  intro X ℓ E hℓ hℓ3 hcop haE
  refine (h X ℓ E hℓ hℓ3 hcop haE).trans ?_
  have hℓpos : 0 < ℓ := hℓ.pos
  have hLpos : 0 < quadModulus220 ℓ m := by
    unfold quadModulus220
    exact Nat.lcm_pos (by omega) hm
  have hφinv : (((2 * ℓ).totient : ℝ))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsub : (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d)
      ⊆ Finset.Icc 2 (quadModulus220 ℓ m) := by
    intro d hd
    obtain ⟨hdmem, hd2⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hdmem
    exact Finset.mem_Icc.mpr ⟨hd2, Nat.le_of_dvd hLpos hdvd⟩
  have hinner : (((2 * ℓ).totient : ℝ))⁻¹
        * (∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
            primNormSum221 X d)
      ≤ (quadModulus220 ℓ m : ℝ) * primAbsSum166 (quadModulus220 ℓ m) X := by
    calc (((2 * ℓ).totient : ℝ))⁻¹
          * (∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
              primNormSum221 X d)
        ≤ ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
            primNormSum221 X d := by
          have hnn : 0 ≤ ∑ d ∈ (quadModulus220 ℓ m).divisors.filter
                (fun d => 2 ≤ d), primNormSum221 X d :=
            Finset.sum_nonneg fun d _ => primNormSum221_nonneg X d
          calc (((2 * ℓ).totient : ℝ))⁻¹
                * (∑ d ∈ (quadModulus220 ℓ m).divisors.filter
                    (fun d => 2 ≤ d), primNormSum221 X d)
              ≤ 1 * (∑ d ∈ (quadModulus220 ℓ m).divisors.filter
                    (fun d => 2 ≤ d), primNormSum221 X d) :=
                mul_le_mul_of_nonneg_right hφinv hnn
            _ = ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
                  primNormSum221 X d := one_mul _
      _ ≤ ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
            ∑ ψ ∈ Finset.univ.filter
                (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              (quadModulus220 ℓ m : ℝ) * (‖psiChi X ψ‖ / (d.totient : ℝ)) := by
          apply Finset.sum_le_sum
          intro d hd
          obtain ⟨hdmem, hd2⟩ := Finset.mem_filter.mp hd
          obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hdmem
          have hdpos : 0 < d := by omega
          have hφpos : (0 : ℝ) < (d.totient : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr hdpos
          have hφdle : (d.totient : ℝ) ≤ (quadModulus220 ℓ m : ℝ) := by
            exact_mod_cast (Nat.totient_le d).trans
              (Nat.le_of_dvd hLpos hdvd)
          unfold primNormSum221
          apply Finset.sum_le_sum
          intro ψ _
          calc ‖psiChi X ψ‖
              = (d.totient : ℝ) * (‖psiChi X ψ‖ / (d.totient : ℝ)) := by
                field_simp
            _ ≤ (quadModulus220 ℓ m : ℝ)
                  * (‖psiChi X ψ‖ / (d.totient : ℝ)) :=
                mul_le_mul_of_nonneg_right hφdle
                  (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      _ = (quadModulus220 ℓ m : ℝ)
            * ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
              ∑ ψ ∈ Finset.univ.filter
                  (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
                ‖psiChi X ψ‖ / (d.totient : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.mul_sum]
      _ ≤ (quadModulus220 ℓ m : ℝ)
            * ∑ d ∈ Finset.Icc 2 (quadModulus220 ℓ m),
              ∑ ψ ∈ Finset.univ.filter
                  (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
                ‖psiChi X ψ‖ / (d.totient : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun d _ _ => Finset.sum_nonneg fun ψ _ =>
                div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)))
            (Nat.cast_nonneg _)
      _ = (quadModulus220 ℓ m : ℝ) * primAbsSum166 (quadModulus220 ℓ m) X :=
          rfl
  linarith [hinner]

/-- **Grouped per-level bound:** under `QuadGrouped221 k m`, the
canonical quadratic stratum at level `ℓ` is at most
`weight221 ℓ · (grouped primitive sum) + (2ℓ)⁻¹(ω(L)log X + √X)`. -/
theorem quadStratumC220_le_grouped221 {k : ℤ} {m X ℓ : ℕ}
    (hk : k ≠ 0) (hgroup : QuadGrouped221 k m) (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    (hcopE : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), Nat.Coprime p m) :
    quadStratumC220 X ℓ k
      ≤ weight221 ℓ
          * (∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
              primNormSum221 X d)
        + (2 * (ℓ : ℝ))⁻¹
          * (((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
            + Real.sqrt X) := by
  have haE : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), (k : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact k_intCast_ne_zero_of_not_mem_Ek' hℓ hk hpprime hpE
  have hg := hgroup X ℓ (Ek' ℓ k) hℓ hℓ3 hcopE haE
  have hnormeq : ‖kummerCharSumC220 X ℓ k (Ek' ℓ k) ℓ‖
      = ‖quadSum220 X ℓ k (Ek' ℓ k)‖ := by
    rw [kummerCharSumC220_at_l_eq_quadSum220 hℓ.pos haE]
  unfold quadStratumC220
  rw [hnormeq]
  calc (2 * (ℓ : ℝ))⁻¹ * ‖quadSum220 X ℓ k (Ek' ℓ k)‖
      ≤ (2 * (ℓ : ℝ))⁻¹
          * ((((2 * ℓ).totient : ℝ))⁻¹
              * (∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
                  primNormSum221 X d)
            + ((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
            + Real.sqrt X) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = weight221 ℓ
          * (∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
              primNormSum221 X d)
        + (2 * (ℓ : ℝ))⁻¹
          * (((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
            + Real.sqrt X) := by
        unfold weight221
        ring

/-- **Grouped per-level bound with crude tail:** the `ω(L)` factor is
majorised by `m + 2` (`primeFactors_card_quadModulus_cast_le221`). -/
theorem quadStratumC220_le_grouped_tail221 {k : ℤ} {m X ℓ : ℕ}
    (hk : k ≠ 0) (hm : 0 < m) (hgroup : QuadGrouped221 k m) (hℓ : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) (hX : 1 ≤ X)
    (hcopE : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), Nat.Coprime p m) :
    quadStratumC220 X ℓ k
      ≤ weight221 ℓ
          * (∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
              primNormSum221 X d)
        + (2 * (ℓ : ℝ))⁻¹
          * (((m : ℝ) + 2) * Real.log X + Real.sqrt X) := by
  have hmain := quadStratumC220_le_grouped221 hk hgroup hℓ hℓ3 hcopE
  have hω := primeFactors_card_quadModulus_cast_le221 hℓ hm
  have hlognn : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hX)
  have htail : (((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
        + Real.sqrt X)
      ≤ ((m : ℝ) + 2) * Real.log X + Real.sqrt X := by
    have h1 : ((quadModulus220 ℓ m).primeFactors.card : ℝ) * Real.log X
        ≤ ((m : ℝ) + 2) * Real.log X :=
      mul_le_mul_of_nonneg_right hω hlognn
    linarith
  refine hmain.trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by positivity))

/-! ## 4. Multiplicity-weighted regrouping of the grouped sum -/

/-- **Regrouping lemma (the heart of Phase 221):** for any subset
`S0` of levels whose combined moduli `L = lcm(2ℓ,m)` are `≤ Qstar`
(in BV range), the grouped main sum over `S0` is at most
`(m/2)·C·X/(log X)^A` under `BVChi166 A C` (with `0 ≤ C`).
Proof: swap the `ℓ`- and `d`-sums (indicator form), collecting for
each conductor `d` the multiplicity weight
`W_d = Σ_{ℓ∈S0, d∣L_ℓ} (2ℓ)⁻¹φ(2ℓ)⁻¹ ≤ multWeight221 m X d`;
the unconditional bound `φ(d)·W_d ≤ m/2`
(`totient_mul_multWeight_le221`) then gives
`Σ_d Σ^* ‖ψ‖·W_d ≤ (m/2)·Σ_d Σ^* ‖ψ‖/φ(d) ≤ (m/2)·primAbsSum166`,
and BV closes.  The log exponent is therefore **exactly `A`**:
no `log X` factor arises from the multiplicity sum. -/
theorem mainSum221_le {A : ℕ} {C : ℝ} (hBV : BVChi166 A C) (hC : 0 ≤ C)
    {m X Qstar : ℕ} (hm : 0 < m) (hX : 2 ≤ X) {S0 : Finset ℕ}
    (hS0 : S0 ⊆ levelRange169 X)
    (hLle : ∀ ℓ ∈ S0, quadModulus220 ℓ m ≤ Qstar)
    (hQrange : (Qstar : ℝ)
      ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1)) :
    (∑ ℓ ∈ S0, weight221 ℓ
      * ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
          primNormSum221 X d)
      ≤ (m : ℝ) / 2 * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
  classical
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hRHSnn : 0 ≤ (m : ℝ) / 2 * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
    mul_nonneg (by positivity)
      (div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hlogpos.le A))
  have hLpos : ∀ ℓ ∈ S0, 0 < quadModulus220 ℓ m := by
    intro ℓ hℓ
    obtain ⟨h3, -, -, -⟩ := mem_levelRange169.mp (hS0 hℓ)
    unfold quadModulus220
    exact Nat.lcm_pos (by omega) hm
  by_cases hQ : 2 ≤ Qstar
  · -- Embed each divisor sum into `Icc 2 Qstar` in indicator form.
    have hle_Icc : ∀ ℓ ∈ S0,
        (∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
            primNormSum221 X d)
          ≤ ∑ d ∈ Finset.Icc 2 Qstar,
              (if d ∣ quadModulus220 ℓ m then primNormSum221 X d else 0) := by
      intro ℓ hℓ
      have hsub : (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d)
          ⊆ Finset.Icc 2 Qstar := by
        intro d hd
        obtain ⟨hdmem, hd2⟩ := Finset.mem_filter.mp hd
        obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hdmem
        exact Finset.mem_Icc.mpr
          ⟨hd2, (Nat.le_of_dvd (hLpos ℓ hℓ) hdvd).trans (hLle ℓ hℓ)⟩
      calc (∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
              primNormSum221 X d)
          = ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
              (if d ∣ quadModulus220 ℓ m then primNormSum221 X d else 0) := by
            apply Finset.sum_congr rfl
            intro d hd
            have hdvd : d ∣ quadModulus220 ℓ m :=
              (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
            rw [ite_eq_left hdvd]
        _ ≤ ∑ d ∈ Finset.Icc 2 Qstar,
              (if d ∣ quadModulus220 ℓ m then primNormSum221 X d else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
            intro d _ _
            by_cases h : d ∣ quadModulus220 ℓ m
            · rw [ite_eq_left h]
              exact primNormSum221_nonneg X d
            · rw [ite_eq_right h]
    -- Swap the `ℓ` and `d` sums and collect the multiplicity weight.
    have hswap_le : (∑ ℓ ∈ S0, weight221 ℓ
          * ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
              primNormSum221 X d)
        ≤ ∑ d ∈ Finset.Icc 2 Qstar,
            multWeight221 m X d * primNormSum221 X d := by
      calc (∑ ℓ ∈ S0, weight221 ℓ
              * ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
                  primNormSum221 X d)
          ≤ ∑ ℓ ∈ S0, weight221 ℓ
              * ∑ d ∈ Finset.Icc 2 Qstar,
                  (if d ∣ quadModulus220 ℓ m then primNormSum221 X d else 0) :=
            Finset.sum_le_sum fun ℓ hℓ =>
              mul_le_mul_of_nonneg_left (hle_Icc ℓ hℓ) (weight221_nonneg ℓ)
        _ = ∑ ℓ ∈ S0, ∑ d ∈ Finset.Icc 2 Qstar,
              weight221 ℓ
                * (if d ∣ quadModulus220 ℓ m then primNormSum221 X d else 0) := by
            apply Finset.sum_congr rfl
            intro ℓ _
            rw [Finset.mul_sum]
        _ = ∑ d ∈ Finset.Icc 2 Qstar, ∑ ℓ ∈ S0,
              weight221 ℓ
                * (if d ∣ quadModulus220 ℓ m then primNormSum221 X d else 0) :=
            Finset.sum_comm
        _ = ∑ d ∈ Finset.Icc 2 Qstar, ∑ ℓ ∈ S0,
              (if d ∣ quadModulus220 ℓ m
                then weight221 ℓ * primNormSum221 X d else 0) := by
            apply Finset.sum_congr rfl
            intro d _
            apply Finset.sum_congr rfl
            intro ℓ _
            by_cases h : d ∣ quadModulus220 ℓ m <;> simp [h]
        _ = ∑ d ∈ Finset.Icc 2 Qstar,
              ((∑ ℓ ∈ S0.filter (fun ℓ => d ∣ quadModulus220 ℓ m),
                  weight221 ℓ) * primNormSum221 X d) := by
            apply Finset.sum_congr rfl
            intro d _
            rw [Finset.sum_mul, Finset.sum_filter]
        _ ≤ ∑ d ∈ Finset.Icc 2 Qstar,
              multWeight221 m X d * primNormSum221 X d := by
            apply Finset.sum_le_sum
            intro d _
            have hsubf : S0.filter (fun ℓ => d ∣ quadModulus220 ℓ m)
                ⊆ (levelRange169 X).filter
                    (fun ℓ => d ∣ quadModulus220 ℓ m) :=
              Finset.filter_subset_filter _ hS0
            have hsumle : (∑ ℓ ∈ S0.filter
                    (fun ℓ => d ∣ quadModulus220 ℓ m), weight221 ℓ)
                ≤ ∑ ℓ ∈ (levelRange169 X).filter
                    (fun ℓ => d ∣ quadModulus220 ℓ m), weight221 ℓ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubf
                (fun ℓ _ _ => weight221_nonneg ℓ)
            unfold multWeight221
            exact mul_le_mul_of_nonneg_right hsumle (primNormSum221_nonneg X d)
    -- Per-conductor bound `W_d · Σ^*‖ψ‖ ≤ (m/2)·Σ^*‖ψ‖/φ(d)`.
    have hterm_bound : ∀ d ∈ Finset.Icc 2 Qstar,
        multWeight221 m X d * primNormSum221 X d
          ≤ (m : ℝ) / 2
            * ∑ ψ ∈ Finset.univ.filter
                (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              ‖psiChi X ψ‖ / (d.totient : ℝ) := by
      intro d hd
      obtain ⟨hd2, -⟩ := Finset.mem_Icc.mp hd
      have hdpos : 0 < d := by omega
      have hφpos : (0 : ℝ) < (d.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hdpos
      have hφW : (d.totient : ℝ) * multWeight221 m X d ≤ (m : ℝ) / 2 :=
        totient_mul_multWeight_le221 hm hdpos hX
      calc multWeight221 m X d * primNormSum221 X d
          = ∑ ψ ∈ Finset.univ.filter
                (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              (‖psiChi X ψ‖ / (d.totient : ℝ))
                * ((d.totient : ℝ) * multWeight221 m X d) := by
            unfold primNormSum221
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ψ _
            have heq : (‖psiChi X ψ‖ / (d.totient : ℝ))
                  * ((d.totient : ℝ) * multWeight221 m X d)
                = ‖psiChi X ψ‖ * multWeight221 m X d := by
              field_simp
            rw [heq, mul_comm]
        _ ≤ ∑ ψ ∈ Finset.univ.filter
                (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              (‖psiChi X ψ‖ / (d.totient : ℝ)) * ((m : ℝ) / 2) :=
            Finset.sum_le_sum fun ψ _ =>
              mul_le_mul_of_nonneg_left hφW
                (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
        _ = (m : ℝ) / 2
              * ∑ ψ ∈ Finset.univ.filter
                  (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
                ‖psiChi X ψ‖ / (d.totient : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ψ _
            ring
    have hBV' : primAbsSum166 Qstar X
        ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      hBV X Qstar (by omega) hX hQrange
    calc (∑ ℓ ∈ S0, weight221 ℓ
            * ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
                primNormSum221 X d)
        ≤ ∑ d ∈ Finset.Icc 2 Qstar,
            multWeight221 m X d * primNormSum221 X d := hswap_le
      _ ≤ ∑ d ∈ Finset.Icc 2 Qstar, (m : ℝ) / 2
            * ∑ ψ ∈ Finset.univ.filter
                (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              ‖psiChi X ψ‖ / (d.totient : ℝ) :=
          Finset.sum_le_sum hterm_bound
      _ = (m : ℝ) / 2 * primAbsSum166 Qstar X := by
          unfold primAbsSum166
          rw [Finset.mul_sum]
      _ ≤ (m : ℝ) / 2 * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left hBV' (by positivity)
  · -- `Qstar < 2`: every inner divisor sum is empty.
    have hzero : (∑ ℓ ∈ S0, weight221 ℓ
          * ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
              primNormSum221 X d) = 0 := by
      apply Finset.sum_eq_zero
      intro ℓ hℓ
      have hsum0 : (∑ d ∈ (quadModulus220 ℓ m).divisors.filter
            (fun d => 2 ≤ d), primNormSum221 X d) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        exfalso
        obtain ⟨hdmem, hd2⟩ := Finset.mem_filter.mp hd
        obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hdmem
        have hdle : d ≤ Qstar :=
          (Nat.le_of_dvd (hLpos ℓ hℓ) hdvd).trans (hLle ℓ hℓ)
        omega
      rw [hsum0, mul_zero]
    rw [hzero]
    exact hRHSnn

/-! ## 5. The summed quadratic stratum, split at the BV range -/

/-- BV-range level cut: `T` is the largest level bound with
`2T·m ≤ ⌊√X/(log X)^(A+1)⌋₊`, so `lcm(2ℓ,m) ≤ 2ℓm ≤ √X/(log X)^(A+1)`
for `ℓ ≤ T`. -/
noncomputable def bvCut221 (X A m : ℕ) : ℕ :=
  ⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1)⌋₊ / (2 * m)

/-- **Summed quadratic stratum (`quadratic_stratum_summed221`, Tier B:**
conditional on the named inputs `BVChi166 A C` (with `0 ≤ C`) and
`QuadGrouped221 k m`).  Split at `T = bvCut221 X A m`:

* small levels `ℓ ≤ T` use the grouped bound + regrouping
  (`mainSum221_le`): main term `(m/2)·C·X/(log X)^A` — exponent
  **exactly `A`**, no log loss from multiplicity, because
  `φ(d)·W_d ≤ m/2` uniformly — plus the small tail
  `((m+2)log X + √X)(1+log X)/2`;
* large levels `ℓ > T` use the unconditional trivial bound
  (`quadStratumC220_le_trivial220`): tail
  `(X·(2(T+1))⁻¹ + 1)(1+log X)/2`.

So the summed main term is `C'·X/(log X)^A` with `C' = (m/2)C`
(exponent `A - 0`), plus the two explicit tails.  Contrast the
naive per-level sum in Phase 220, which loses a factor
`#(levels) ≈ √X log X`. -/
theorem quadratic_stratum_summed221 {A : ℕ} {C : ℝ} (hBV : BVChi166 A C)
    (hC : 0 ≤ C) {k : ℤ} {m : ℕ} (hk : k ≠ 0) (hm : 0 < m)
    (hgroup : QuadGrouped221 k m) {X : ℕ} (hX : 2 ≤ X)
    (hcop : ∀ ℓ ∈ levelRange169 X,
      ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), Nat.Coprime p m) :
    (∑ ℓ ∈ levelRange169 X, quadStratumC220 X ℓ k)
      ≤ (m : ℝ) / 2 * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
        + (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ))
          * ((1 + Real.log (X : ℝ)) / 2)
        + (((X : ℝ) * (2 * ((bvCut221 X A m : ℝ) + 1))⁻¹ + 1))
          * ((1 + Real.log (X : ℝ)) / 2) := by
  classical
  have hX1 : 1 ≤ X := by omega
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlognn : 0 ≤ Real.log (X : ℝ) := hlogpos.le
  set T : ℕ := bvCut221 X A m with hTdef
  set S0 : Finset ℕ :=
    (levelRange169 X).filter (fun ℓ => ℓ ≤ T) with hS0def
  set S1 : Finset ℕ :=
    (levelRange169 X).filter (fun ℓ => ¬ ℓ ≤ T) with hS1def
  have hS0sub : S0 ⊆ levelRange169 X := Finset.filter_subset _ _
  have hS1sub : S1 ⊆ levelRange169 X := Finset.filter_subset _ _
  have hQrange_floor :
      ((⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1)⌋₊ : ℕ) : ℝ)
        ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) :=
    Nat.floor_le (div_nonneg (Real.sqrt_nonneg _)
      (pow_nonneg hlogpos.le _))
  have hsmall_le : ∀ ℓ ∈ S0,
      quadModulus220 ℓ m
        ≤ ⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1)⌋₊ := by
    intro ℓ hℓ
    rw [hS0def] at hℓ
    obtain ⟨-, hℓT⟩ := Finset.mem_filter.mp hℓ
    calc quadModulus220 ℓ m ≤ 2 * ℓ * m := quadModulus220_le ℓ m
      _ ≤ 2 * T * m := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left 2 hℓT
      _ = (2 * m) * T := by ring
      _ ≤ ⌊Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1)⌋₊ := by
          rw [hTdef]
          unfold bvCut221
          exact Nat.mul_div_le _ _
  have hmain_small := mainSum221_le hBV hC hm hX hS0sub hsmall_le hQrange_floor
  have htailcoeff_nn :
      0 ≤ ((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ) :=
    add_nonneg (mul_nonneg (by positivity) hlognn) (Real.sqrt_nonneg _)
  have hinv_sum_le : ∀ s ⊆ levelRange169 X,
      (∑ ℓ ∈ s, (2 * (ℓ : ℝ))⁻¹) ≤ (1 + Real.log (X : ℝ)) / 2 := by
    intro s hs
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun ℓ _ _ => by positivity)).trans (sum_inv_two_mul_range_le221 hX1)
  -- Small levels: grouped bound, regrouped main term, crude tail.
  have hsmall : (∑ ℓ ∈ S0, quadStratumC220 X ℓ k)
      ≤ (m : ℝ) / 2 * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
        + (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ))
          * ((1 + Real.log (X : ℝ)) / 2) := by
    have htailbound : (∑ ℓ ∈ S0, (2 * (ℓ : ℝ))⁻¹
          * (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ)))
        ≤ (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ))
          * ((1 + Real.log (X : ℝ)) / 2) := by
      calc (∑ ℓ ∈ S0, (2 * (ℓ : ℝ))⁻¹
              * (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ)))
          = ((∑ ℓ ∈ S0, (2 * (ℓ : ℝ))⁻¹)
              * (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ))) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((1 + Real.log (X : ℝ)) / 2)
              * (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ)) :=
            mul_le_mul_of_nonneg_right (hinv_sum_le S0 hS0sub) htailcoeff_nn
        _ = (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ))
              * ((1 + Real.log (X : ℝ)) / 2) := mul_comm _ _
    calc (∑ ℓ ∈ S0, quadStratumC220 X ℓ k)
        ≤ ∑ ℓ ∈ S0, (weight221 ℓ
              * ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
                  primNormSum221 X d
            + (2 * (ℓ : ℝ))⁻¹
              * (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ))) := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          rw [hS0def] at hℓ
          obtain ⟨hℓrange, hℓT⟩ := Finset.mem_filter.mp hℓ
          obtain ⟨hℓ3, -, hℓp, -⟩ := mem_levelRange169.mp hℓrange
          exact quadStratumC220_le_grouped_tail221 hk hm hgroup hℓp hℓ3 hX1
            (hcop ℓ hℓrange)
      _ = (∑ ℓ ∈ S0, weight221 ℓ
              * ∑ d ∈ (quadModulus220 ℓ m).divisors.filter (fun d => 2 ≤ d),
                  primNormSum221 X d)
            + ∑ ℓ ∈ S0, (2 * (ℓ : ℝ))⁻¹
              * (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ)) :=
          Finset.sum_add_distrib
      _ ≤ (m : ℝ) / 2 * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
            + (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ))
              * ((1 + Real.log (X : ℝ)) / 2) :=
          add_le_add hmain_small htailbound
  -- Large levels: trivial bound with `1/ℓ ≤ 1/(T+1)`.
  have hcoeffL_nn :
      0 ≤ (X : ℝ) * (2 * ((T : ℝ) + 1))⁻¹ + 1 := by positivity
  have hlarge : (∑ ℓ ∈ S1, quadStratumC220 X ℓ k)
      ≤ (((X : ℝ) * (2 * ((T : ℝ) + 1))⁻¹ + 1))
          * ((1 + Real.log (X : ℝ)) / 2) := by
    have hterm_large : ∀ ℓ ∈ S1, quadStratumC220 X ℓ k
        ≤ (2 * (ℓ : ℝ))⁻¹
          * ((X : ℝ) * (2 * ((T : ℝ) + 1))⁻¹ + 1) := by
      intro ℓ hℓ
      rw [hS1def] at hℓ
      obtain ⟨hℓrange, hℓT⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨-, -, hℓp, -⟩ := mem_levelRange169.mp hℓrange
      have hℓT1_nat : T + 1 ≤ ℓ := by omega
      have hℓT1R : (T : ℝ) + 1 ≤ (ℓ : ℝ) := by
        have hcast : (((T + 1 : ℕ)) : ℝ) ≤ (ℓ : ℝ) := by
          exact_mod_cast hℓT1_nat
        push_cast at hcast
        exact hcast
      have hinv_le : (2 * (ℓ : ℝ))⁻¹ ≤ (2 * ((T : ℝ) + 1))⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have htriv := quadStratumC220_le_trivial220 hℓp hk (X := X) (ℓ := ℓ)
      calc quadStratumC220 X ℓ k
          ≤ (2 * (ℓ : ℝ))⁻¹ * ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) := htriv
        _ = (2 * (ℓ : ℝ))⁻¹ * ((X : ℝ) * (2 * (ℓ : ℝ))⁻¹ + 1) := by
            rw [div_eq_mul_inv]
        _ ≤ (2 * (ℓ : ℝ))⁻¹
              * ((X : ℝ) * (2 * ((T : ℝ) + 1))⁻¹ + 1) := by
            have h1 : (X : ℝ) * (2 * (ℓ : ℝ))⁻¹ + 1
                ≤ (X : ℝ) * (2 * ((T : ℝ) + 1))⁻¹ + 1 := by
              have hmul := mul_le_mul_of_nonneg_left hinv_le
                (Nat.cast_nonneg X)
              linarith
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (∑ ℓ ∈ S1, quadStratumC220 X ℓ k)
        ≤ ∑ ℓ ∈ S1, (2 * (ℓ : ℝ))⁻¹
              * ((X : ℝ) * (2 * ((T : ℝ) + 1))⁻¹ + 1) :=
          Finset.sum_le_sum hterm_large
      _ = ((∑ ℓ ∈ S1, (2 * (ℓ : ℝ))⁻¹)
            * ((X : ℝ) * (2 * ((T : ℝ) + 1))⁻¹ + 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((1 + Real.log (X : ℝ)) / 2)
            * ((X : ℝ) * (2 * ((T : ℝ) + 1))⁻¹ + 1) :=
          mul_le_mul_of_nonneg_right (hinv_sum_le S1 hS1sub) hcoeffL_nn
      _ = (((X : ℝ) * (2 * ((T : ℝ) + 1))⁻¹ + 1))
            * ((1 + Real.log (X : ℝ)) / 2) := mul_comm _ _
  have hsplit : (∑ ℓ ∈ levelRange169 X, quadStratumC220 X ℓ k)
      = (∑ ℓ ∈ S0, quadStratumC220 X ℓ k)
        + (∑ ℓ ∈ S1, quadStratumC220 X ℓ k) := by
    rw [hS0def, hS1def]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  exact add_le_add hsmall hlarge

/-- **Pure form of the summed bound:** under the explicit absorption
hypothesis `smalltail + largetail ≤ X/(log X)^A` (which holds for
large `X` since `T ≈ √X/(2m(log X)^(A+1))` makes the large tail
`≪ X/(log X)^A`, but is kept as a hypothesis here),
`Σ_ℓ quadStratum ≤ ((m/2)·C + 1)·X/(log X)^A`: exponent **exactly
`A`**, constant `C' = (m/2)C + 1`. -/
theorem quadratic_stratum_summed221_pure {A : ℕ} {C : ℝ} (hBV : BVChi166 A C)
    (hC : 0 ≤ C) {k : ℤ} {m : ℕ} (hk : k ≠ 0) (hm : 0 < m)
    (hgroup : QuadGrouped221 k m) {X : ℕ} (hX : 2 ≤ X)
    (hcop : ∀ ℓ ∈ levelRange169 X,
      ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), Nat.Coprime p m)
    (habsorb : (((m : ℝ) + 2) * Real.log (X : ℝ) + Real.sqrt (X : ℝ))
          * ((1 + Real.log (X : ℝ)) / 2)
        + (((X : ℝ) * (2 * ((bvCut221 X A m : ℝ) + 1))⁻¹ + 1))
          * ((1 + Real.log (X : ℝ)) / 2)
      ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A) :
    (∑ ℓ ∈ levelRange169 X, quadStratumC220 X ℓ k)
      ≤ (((m : ℝ) / 2) * C + 1) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
  have hmain := quadratic_stratum_summed221 hBV hC hk hm hgroup hX hcop
  have heq : (((m : ℝ) / 2) * C + 1) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A)
      = (m : ℝ) / 2 * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
        + (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  rw [heq]
  linarith [hmain, habsorb]

end ProofGen.Erdos479
