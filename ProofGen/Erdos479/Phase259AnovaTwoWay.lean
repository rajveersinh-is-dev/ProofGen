module

public import ProofGen.Erdos479.Phase257Orbit3DOF

/-!
# Erdős Problem 479: Phase 259 — weighted two-way ANOVA, Kummer sign splitting,
`χ²` pair identity, and E-set removability

Implementation of `research/wave16/WALL_kummer_R2.md` items (ii) and (iii).

## Part 1: the weighted 2×2 ANOVA identity

`twoWay_anova_2x2` is the general exact identity for a 2×2 table with cell
weights `w₁₁ = 1`, `w₁₂ = b`, `w₂₁ = a`, `w₂₂ = ab` and residual entries
`R_ij` summing to zero: the weighted Pearson sum splits into two main
effects and one rank-1 interaction term.

Two specialisations are recorded:

* `twoWay_anova_2x2_threeDOF` (`a = b = ℓ−1`) is the exact algebra behind
  `orbitWeighted2D_eq_threeDOF257` (Phase 257), whose core
  `threeDOF_algebra` is private upstream;
* `twoWay_anova_2x2_kummerPair` (`a = ℓ−1`, `b = 1`) is the Kummer pair
  `(w, ε) ∈ μ_ℓ × μ_2` form: a `w`-marginal, a sign main effect and a
  sign×order interaction.

## Part 2: the `χ²` pair identity

`two_mul_chiSq221_eq_chiSqMuL_add_signFibreSq` proves the second exact
identity `2χ²_{2ℓ} = χ²_{μ_ℓ}(z²) + ∑_v S_v²`, where `S_v` is the sign
fibre sum over the fibre `z² = v`.

## Part 3: E-set removability

On the AP `p ∈ Ek' ℓ k ↔ p ∣ k.natAbs` (`mem_Ek'_iff_of_mem_apFinset169_empty`),
so `E4'` is invisible (`apFinset169_E4'_eq_empty169`) and the total AP-count
deficit of `Ek'` over all levels is `O(1)` (`sum_card_apFinset169_diff_le169`).
The final statement `apFinset169_E4'_eq_Ek'_of_all_but_finite259` says the
`a = 4` and `a = k` AP finsets coincide on all but a bounded number of levels.

Erdős 479 remains **OPEN**: nothing here bounds any character sum.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The weighted 2×2 ANOVA algebra -/

/-- **Weighted 2×2 ANOVA (residual form; memo `WALL_kummer_R2.md` (K4)).**
For cell weights `w₁₁ = 1`, `w₁₂ = b`, `w₂₁ = a`, `w₂₂ = ab` and residuals
`R_ij` with `∑ R_ij = 0`, the weighted Pearson statistic splits into two main
effects and one interaction rank-1 term.

`a = b = ℓ−1` is the 3-DOF identity (`twoWay_anova_2x2_threeDOF`), and
`a = ℓ−1, b = 1` is the Kummer pair `(w, ε)` at prime `ℓ`
(`twoWay_anova_2x2_kummerPair`). -/
theorem twoWay_anova_2x2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {R11 R12 R21 R22 : ℝ} (hsum : R11 + R12 + R21 + R22 = 0) :
    R11 ^ 2 + R12 ^ 2 / b + R21 ^ 2 / a + R22 ^ 2 / (a * b) =
      ((R11 + R12) ^ 2 / (1 + b) + (R21 + R22) ^ 2 / (a * (1 + b)))
      + ((R11 + R21) ^ 2 / (1 + a) + (R12 + R22) ^ 2 / (b * (1 + a)))
      + ((1 - a * b) * R11 + (1 + a) * R12 + (1 + b) * R21) ^ 2 /
          (a * b * (1 + a) * (1 + b)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have h1a : 1 + a ≠ 0 := by positivity
  have h1b : 1 + b ≠ 0 := by positivity
  have h22 : R22 = -R11 - R12 - R21 := by linarith
  rw [h22]
  field_simp
  ring

/-- **3-DOF specialization** (`a = b = ℓ−1`): the weighted ANOVA identity is
exactly the algebra of `orbitWeighted2D_eq_threeDOF257` (Phase 257), with the
two axis marginals and the interaction residual. -/
theorem twoWay_anova_2x2_threeDOF {l N O11 O1l Ol1 Oll : ℝ} (hl : 1 < l)
    (hsum : O11 + O1l + Ol1 + Oll = N) :
    (O11 - N / l ^ 2) ^ 2 +
        (O1l - (l - 1) * N / l ^ 2) ^ 2 / (l - 1) +
        (Ol1 - (l - 1) * N / l ^ 2) ^ 2 / (l - 1) +
        (Oll - (l - 1) ^ 2 * N / l ^ 2) ^ 2 / (l - 1) ^ 2 =
      (((O11 + O1l) - N / l) ^ 2 + ((O11 + Ol1) - N / l) ^ 2) / (l - 1) +
        (l / (l - 1)) ^ 2 *
          (O11 - (O11 + O1l) / l - (O11 + Ol1) / l + N / l ^ 2) ^ 2 := by
  have hl0 : (0 : ℝ) < l - 1 := by linarith
  have hOll : Oll = N - O11 - O1l - Ol1 := by linarith
  rw [hOll]
  have hsq : (l - 1) * (l - 1) = (l - 1) ^ 2 := by ring
  rw [← hsq]
  have h2way := twoWay_anova_2x2 (a := l - 1) (b := l - 1) hl0 hl0
    (R11 := O11 - N / l ^ 2) (R12 := O1l - (l - 1) * N / l ^ 2)
    (R21 := Ol1 - (l - 1) * N / l ^ 2)
    (R22 := N - O11 - O1l - Ol1 - (l - 1) * (l - 1) * N / l ^ 2) (by field_simp; ring)
  rw [h2way]
  field_simp
  ring

/-- **Kummer pair specialization** (`a = ℓ−1`, `b = 1`): for the sign table
`(w, ε) ∈ μ_ℓ × μ_2` the weighted ANOVA identity reads as
`w`-marginal + sign main effect + sign×order interaction. -/
theorem twoWay_anova_2x2_kummerPair {l : ℝ} (hl : 1 < l) {R11 R12 R21 R22 : ℝ}
    (hsum : R11 + R12 + R21 + R22 = 0) :
    R11 ^ 2 + R12 ^ 2 + R21 ^ 2 / (l - 1) + R22 ^ 2 / (l - 1) =
      ((R11 + R12) ^ 2 / 2 + (R21 + R22) ^ 2 / (2 * (l - 1)))
      + ((R11 + R21) ^ 2 / l + (R12 + R22) ^ 2 / l)
      + ((2 - l) * R11 + l * R12 + 2 * R21) ^ 2 / (2 * l * (l - 1)) := by
  have hl0 : (0 : ℝ) < l - 1 := by linarith
  have h := twoWay_anova_2x2 (a := l - 1) (b := 1) hl0 one_pos
    (R11 := R11) (R12 := R12) (R21 := R21) (R22 := R22) hsum
  simp only [div_one, mul_one] at h
  rw [h]
  field_simp
  ring

/-! ## 2. E-set removability on the AP -/

/-- A member of the AP finset (prime `p`, `2ℓ ∣ p−1`) is neither `2` nor `ℓ`. -/
theorem not_mem_pair_of_mem_apFinset169_empty {X ℓ p : ℕ} (hℓ : ℓ.Prime)
    (hp : p ∈ apFinset169 X ℓ ∅) : p ∉ ({2, ℓ} : Finset ℕ) := by
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  intro hmem
  rcases Finset.mem_insert.mp hmem with rfl | h2
  · have h1 : 2 * ℓ ∣ 1 := hdvd
    have hle := Nat.le_of_dvd (by norm_num) h1
    have := hℓ.two_le
    omega
  · rw [Finset.mem_singleton] at h2
    rw [h2] at hdvd
    have hpos : 0 < ℓ - 1 := by have := hℓ.two_le; omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega

/-- **On the AP, the `Ek'` exception set is exactly the primes dividing `k`.** -/
theorem mem_Ek'_iff_of_mem_apFinset169_empty {X ℓ p : ℕ} {k : ℤ}
    (hℓ : ℓ.Prime) (hk : k ≠ 0) (hp : p ∈ apFinset169 X ℓ ∅) :
    p ∈ Ek' ℓ k ↔ p ∣ k.natAbs := by
  constructor
  · intro hpE
    have hsub := Ek'_subset hℓ hk hpE
    rcases Finset.mem_union.mp hsub with h2l | hk'
    · exact absurd h2l (not_mem_pair_of_mem_apFinset169_empty hℓ hp)
    · exact (Nat.mem_primeFactors.mp hk').2.1
  · intro hd
    obtain ⟨-, -, hpprime, -, -⟩ := mem_apFinset169.mp hp
    exact mem_Ekprime_of_prime_dvd169 hℓ hk hpprime hd

/-- **`E4'` is literally invisible on the AP:** `E4' ⊆ {2, ℓ}` and the AP
excludes both. -/
theorem apFinset169_E4'_eq_empty169 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    apFinset169 X ℓ (E4' ℓ k) = apFinset169 X ℓ ∅ := by
  ext p
  rw [mem_apFinset169, mem_apFinset169]
  constructor
  · rintro ⟨h2, hX, hpp, -, hdvd⟩
    exact ⟨h2, hX, hpp, by simp, hdvd⟩
  · rintro ⟨h2, hX, hpp, -, hdvd⟩
    exact ⟨h2, hX, hpp, fun hpE =>
      not_mem_pair_of_mem_apFinset169_empty hℓ
        (mem_apFinset169.mpr ⟨h2, hX, hpp, by simp, hdvd⟩) (E4'_subset hℓ hk hpE), hdvd⟩

/-- **`Ek'` only removes the fixed primes dividing `k`.** -/
theorem apFinset169_Ek'_eq_filter169 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    apFinset169 X ℓ (Ek' ℓ k) =
      (apFinset169 X ℓ ∅).filter (fun p => p ∉ k.natAbs.primeFactors) := by
  ext p
  rw [mem_apFinset169, Finset.mem_filter, mem_apFinset169]
  constructor
  · rintro ⟨h2, hX, hpp, hpE, hdvd⟩
    exact ⟨⟨h2, hX, hpp, by simp, hdvd⟩, fun hpf =>
      hpE (mem_Ekprime_of_prime_dvd169 hℓ hk hpp (Nat.mem_primeFactors.mp hpf).2.1)⟩
  · rintro ⟨⟨h2, hX, hpp, -, hdvd⟩, hpf⟩
    refine ⟨h2, hX, hpp, fun hpE => ?_, hdvd⟩
    rcases Finset.mem_union.mp (Ek'_subset hℓ hk hpE) with h2l | hk'
    · exact not_mem_pair_of_mem_apFinset169_empty hℓ
        (mem_apFinset169.mpr ⟨h2, hX, hpp, by simp, hdvd⟩) h2l
    · exact hpf hk'

/-- **Per level, the AP count differs by at most `ω(k)`.** -/
theorem card_apFinset169_diff_le169 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (apFinset169 X ℓ ∅).card - (apFinset169 X ℓ (Ek' ℓ k)).card ≤
      k.natAbs.primeFactors.card := by
  rw [apFinset169_Ek'_eq_filter169 hℓ hk]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := apFinset169 X ℓ ∅) (p := fun p => p ∉ k.natAbs.primeFactors)
  have hle : ((apFinset169 X ℓ ∅).filter
      (fun p => ¬ p ∉ k.natAbs.primeFactors)).card ≤ k.natAbs.primeFactors.card := by
    refine Finset.card_le_card ?_
    intro p hp
    simpa using (Finset.mem_filter.mp hp).2
  omega

/-- **Common tail:** once `ℓ > (p−1)/2` for every prime `p ∣ k`, the `a = k`
and `a = 4` AP finsets coincide. -/
theorem apFinset169_Ek'_eq_E4'_of_gt169 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (hbig : ∀ p ∈ k.natAbs.primeFactors, (p - 1) / 2 < ℓ) :
    apFinset169 X ℓ (Ek' ℓ k) = apFinset169 X ℓ (E4' ℓ k) := by
  rw [apFinset169_E4'_eq_empty169 hℓ hk, apFinset169_Ek'_eq_filter169 hℓ hk]
  refine (Finset.filter_eq_self).mpr ?_
  intro p hp
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  intro hpf
  have hpos : 0 < p - 1 := by have := hpprime.two_le; omega
  have hle := Nat.le_of_dvd hpos hdvd
  have hlt := hbig p hpf
  omega

/-- **Total removal cost is a constant:** the summed AP-count deficit over all
levels is bounded independently of `X`. -/
theorem sum_card_apFinset169_diff_le169 {k : ℤ} (hk : k ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℕ,
      (∑ ℓ ∈ levelRange169 X,
        (((apFinset169 X ℓ ∅).card : ℝ) - (apFinset169 X ℓ (Ek' ℓ k)).card)) ≤ B := by
  refine ⟨∑ p ∈ k.natAbs.primeFactors, (((p - 1) / 2 : ℕ) : ℝ), ?_, ?_⟩
  · positivity
  · intro X
    have hlevel : ∀ ℓ ∈ levelRange169 X,
        (((apFinset169 X ℓ ∅).card : ℝ) - (apFinset169 X ℓ (Ek' ℓ k)).card) ≤
          ((k.natAbs.primeFactors.filter (fun p => 2 * ℓ ∣ p - 1)).card : ℝ) := by
      intro ℓ hℓmem
      have hℓp : ℓ.Prime := (mem_levelRange169.mp hℓmem).2.2.1
      rw [apFinset169_Ek'_eq_filter169 hℓp hk]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := apFinset169 X ℓ ∅) (p := fun p => p ∉ k.natAbs.primeFactors)
      have hsub : (apFinset169 X ℓ ∅).filter
          (fun p => ¬ p ∉ k.natAbs.primeFactors) ⊆
          k.natAbs.primeFactors.filter (fun p => 2 * ℓ ∣ p - 1) := by
        intro p hp
        obtain ⟨hpAP, hppf⟩ := Finset.mem_filter.mp hp
        have hppf' : p ∈ k.natAbs.primeFactors := by simpa using hppf
        obtain ⟨-, -, -, -, hdvd⟩ := mem_apFinset169.mp hpAP
        exact Finset.mem_filter.mpr ⟨hppf', hdvd⟩
      have hcard := Finset.card_le_card hsub
      have hcast : (((apFinset169 X ℓ ∅).card : ℝ) -
            ((apFinset169 X ℓ ∅).filter
              (fun p => p ∉ k.natAbs.primeFactors)).card : ℝ) =
          (((apFinset169 X ℓ ∅).filter
              (fun p => ¬ p ∉ k.natAbs.primeFactors)).card : ℝ) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) hsplit
        push_cast at this
        linarith
      rw [hcast]
      exact_mod_cast hcard
    calc (∑ ℓ ∈ levelRange169 X,
          (((apFinset169 X ℓ ∅).card : ℝ) - (apFinset169 X ℓ (Ek' ℓ k)).card))
        ≤ ∑ ℓ ∈ levelRange169 X,
            ((k.natAbs.primeFactors.filter (fun p => 2 * ℓ ∣ p - 1)).card : ℝ) :=
          Finset.sum_le_sum hlevel
      _ = ∑ p ∈ k.natAbs.primeFactors,
            (((levelRange169 X).filter (fun ℓ => 2 * ℓ ∣ p - 1)).card : ℝ) := by
          have hex : ∀ ℓ : ℕ,
              ((k.natAbs.primeFactors.filter (fun p => 2 * ℓ ∣ p - 1)).card : ℝ) =
                ∑ p ∈ k.natAbs.primeFactors, (if 2 * ℓ ∣ p - 1 then (1 : ℝ) else 0) := by
            intro ℓ
            rw [Finset.card_filter]
            push_cast
            apply Finset.sum_congr rfl
            intro p _
            split <;> simp
          simp only [hex]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.card_filter]
          push_cast
          apply Finset.sum_congr rfl
          intro ℓ _
          split <;> simp
      _ ≤ ∑ p ∈ k.natAbs.primeFactors, (((p - 1) / 2 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpp := (Nat.mem_primeFactors.mp hp).1
          have hsub : (levelRange169 X).filter (fun ℓ => 2 * ℓ ∣ p - 1) ⊆
              Finset.Icc 1 ((p - 1) / 2) := by
            intro ℓ hℓ
            rw [Finset.mem_filter] at hℓ
            obtain ⟨hℓL, hdvd⟩ := hℓ
            obtain ⟨h3, -, -, -⟩ := mem_levelRange169.mp hℓL
            rw [Finset.mem_Icc]
            refine ⟨by omega, ?_⟩
            have hpos : 0 < p - 1 := by have := hpp.two_le; omega
            have hle := Nat.le_of_dvd hpos hdvd
            omega
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hcard
          exact_mod_cast hcard

/-- **Only `O(1)` levels fail the common-tail condition.** -/
theorem card_levelRange_bad_le169 (k : ℤ) :
    ∃ B : ℕ, ∀ X : ℕ,
      ((levelRange169 X).filter
        (fun ℓ => ¬ ∀ p ∈ k.natAbs.primeFactors, (p - 1) / 2 < ℓ)).card ≤ B := by
  refine ⟨∑ p ∈ k.natAbs.primeFactors, (p - 1) / 2, ?_⟩
  intro X
  calc ((levelRange169 X).filter
        (fun ℓ => ¬ ∀ p ∈ k.natAbs.primeFactors, (p - 1) / 2 < ℓ)).card
      ≤ (k.natAbs.primeFactors.biUnion (fun p => Finset.Icc 1 ((p - 1) / 2))).card := by
        apply Finset.card_le_card
        intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        obtain ⟨hℓL, hbad⟩ := hℓ
        obtain ⟨h3, -, -, -⟩ := mem_levelRange169.mp hℓL
        push Not at hbad
        obtain ⟨p, hp, hle⟩ := hbad
        rw [Finset.mem_biUnion]
        exact ⟨p, hp, Finset.mem_Icc.mpr ⟨by omega, hle⟩⟩
    _ ≤ ∑ p ∈ k.natAbs.primeFactors, (Finset.Icc 1 ((p - 1) / 2)).card :=
        Finset.card_biUnion_le
    _ = ∑ p ∈ k.natAbs.primeFactors, (p - 1) / 2 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Nat.card_Icc]
        omega

/-- **E4'/Ek' removal on all but `O(1)` levels:** the `a = 4` and `a = k`
AP finsets coincide except on a bounded number of prime levels. -/
theorem apFinset169_E4'_eq_Ek'_of_all_but_finite259 {k : ℤ} (hk : k ≠ 0) :
    ∃ B : ℕ, ∀ X : ℕ,
      ((levelRange169 X).filter
        (fun ℓ => apFinset169 X ℓ (E4' ℓ k) ≠ apFinset169 X ℓ (Ek' ℓ k))).card ≤ B := by
  obtain ⟨B, hB⟩ := card_levelRange_bad_le169 k
  refine ⟨B, fun X => le_trans ?_ (hB X)⟩
  apply Finset.card_le_card
  intro ℓ hℓ
  rw [Finset.mem_filter] at hℓ ⊢
  refine ⟨hℓ.1, ?_⟩
  intro hgood
  exact hℓ.2 (apFinset169_Ek'_eq_E4'_of_gt169
    (mem_levelRange169.mp hℓ.1).2.2.1 hk hgood).symm

/-! ## 3. The `χ²` pair identity: `μ_{2ℓ} ≅ μ_ℓ × μ_2` -/

/-- Squared Kummer family `w = z²`. -/
noncomputable def kummerSqVal (z : ℕ → ℕ → ℤ → ℂ) : ℕ → ℕ → ℤ → ℂ :=
  fun p ℓ a => (z p ℓ a) ^ 2

/-- The real sign `ε_p = z_p^ℓ ∈ {1, −1}` (meaningful when `z_p^(2ℓ) = 1`). -/
noncomputable def kummerSign237 (z : ℕ → ℕ → ℤ → ℂ) (p ℓ : ℕ) (a : ℤ) : ℝ :=
  if (z p ℓ a) ^ ℓ = 1 then 1 else -1

/-- Fibre sign sum `S_v = ∑_{p : w_p = v} ε_p` over `v ∈ μ_ℓ`. -/
noncomputable def signFibre237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) (v : ℂ) : ℝ :=
  ∑ p ∈ (apFinset169 X ℓ E).filter (fun p => (z p ℓ a) ^ 2 = v),
    kummerSign237 z p ℓ a

/-! ### 3.1 Root-of-unity structure of `μ_{2ℓ}` for odd `ℓ` -/

/-- Membership in `rootsOfUnityFinset221 m` is the `m`-th power equation. -/
private theorem mem_rootsOfUnityFinset221_iff {m : ℕ} (hm : m ≠ 0) {v : ℂ} :
    v ∈ rootsOfUnityFinset221 m ↔ v ^ m = 1 :=
  ⟨pow_eq_one_of_mem_rootsOfUnityFinset221, mem_rootsOfUnityFinset221 hm⟩

/-- `(−w)^{2ℓ} = 1` whenever `w^{2ℓ} = 1`. -/
private theorem neg_pow_two_mul {ℓ : ℕ} {w : ℂ} (hw : w ^ (2 * ℓ) = 1) :
    (-w) ^ (2 * ℓ) = 1 := by
  calc (-w) ^ (2 * ℓ) = ((-w) ^ 2) ^ ℓ := by rw [pow_mul]
    _ = (w ^ 2) ^ ℓ := by rw [neg_sq]
    _ = w ^ (2 * ℓ) := by rw [pow_mul]
    _ = 1 := hw

/-- Negation preserves `μ_{2ℓ}`. -/
private theorem neg_mem_two_mul {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) {w : ℂ}
    (hw : w ∈ rootsOfUnityFinset221 (2 * ℓ)) :
    -w ∈ rootsOfUnityFinset221 (2 * ℓ) := by
  rw [mem_rootsOfUnityFinset221_iff (by omega)] at hw ⊢
  exact neg_pow_two_mul hw

/-- For odd `ℓ`, `μ_{2ℓ}` is the disjoint union of `μ_ℓ` and `−μ_ℓ`. -/
private theorem rootsOfUnityFinset221_two_mul_eq_union_neg {ℓ : ℕ} (hodd : Odd ℓ) :
    rootsOfUnityFinset221 (2 * ℓ) =
      rootsOfUnityFinset221 ℓ ∪ (rootsOfUnityFinset221 ℓ).image (fun v => -v) := by
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hodd
    omega
  ext w
  rw [Finset.mem_union, Finset.mem_image,
    mem_rootsOfUnityFinset221_iff hℓ0,
    mem_rootsOfUnityFinset221_iff (by omega : 2 * ℓ ≠ 0)]
  constructor
  · intro hw
    have hw2 : (w ^ ℓ) ^ 2 = 1 := by
      rw [← pow_mul]
      convert hw using 2
      ring
    have hw1 : w ^ ℓ = 1 ∨ w ^ ℓ = -1 := by
      have hfac : (w ^ ℓ - 1) * (w ^ ℓ + 1) = 0 := by
        linear_combination hw2
      rcases mul_eq_zero.mp hfac with h | h
      · left
        linear_combination h
      · right
        linear_combination h
    rcases hw1 with h | h
    · exact Or.inl h
    · refine Or.inr ⟨-w, ?_, by ring⟩
      rw [mem_rootsOfUnityFinset221_iff hℓ0, hodd.neg_pow, h]
      ring
  · rintro (hw | ⟨u, hu, rfl⟩)
    · rw [mul_comm 2 ℓ, pow_mul, hw, one_pow]
    · have hu2 : u ^ (2 * ℓ) = 1 := by
        rw [mul_comm 2 ℓ, pow_mul, pow_eq_one_of_mem_rootsOfUnityFinset221 hu, one_pow]
      exact neg_pow_two_mul hu2

/-- For odd `ℓ`, `μ_ℓ` and `−μ_ℓ` are disjoint. -/
private theorem disjoint_muL_neg {ℓ : ℕ} (hodd : Odd ℓ) :
    Disjoint (rootsOfUnityFinset221 ℓ) ((rootsOfUnityFinset221 ℓ).image (fun v => -v)) := by
  rw [Finset.disjoint_left]
  intro v hv hvm
  rw [Finset.mem_image] at hvm
  obtain ⟨u, hu, rfl⟩ := hvm
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hodd
    omega
  rw [mem_rootsOfUnityFinset221_iff hℓ0] at hv hu
  rw [hodd.neg_pow, hu] at hv
  norm_num at hv

/-- For odd `ℓ`, summing over `μ_{2ℓ}` is summing over the pairs `{v, −v}`, `v ∈ μ_ℓ`. -/
private theorem sum_two_mul_eq_sum_add_neg {ℓ : ℕ} (hodd : Odd ℓ) (f : ℂ → ℝ) :
    ∑ w ∈ rootsOfUnityFinset221 (2 * ℓ), f w =
      ∑ v ∈ rootsOfUnityFinset221 ℓ, (f v + f (-v)) := by
  rw [rootsOfUnityFinset221_two_mul_eq_union_neg hodd,
    Finset.sum_union (disjoint_muL_neg hodd)]
  have himg : ∑ w ∈ (rootsOfUnityFinset221 ℓ).image (fun v => -v), f w =
      ∑ v ∈ rootsOfUnityFinset221 ℓ, f (-v) := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact neg_injective hxy
  rw [himg, Finset.sum_add_distrib]

/-- Reindexing `μ_ℓ` by the inverse of squaring, `v ↦ v^{(ℓ+1)/2}` (odd `ℓ`). -/
private theorem sum_muL_eq_sum_sqrt {ℓ : ℕ} (hodd : Odd ℓ) (g : ℂ → ℝ) :
    ∑ v ∈ rootsOfUnityFinset221 ℓ, g v =
      ∑ v ∈ rootsOfUnityFinset221 ℓ, g (v ^ ((ℓ + 1) / 2)) := by
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hodd
    omega
  have h2t : 2 * ((ℓ + 1) / 2) = ℓ + 1 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hpow : ∀ v ∈ rootsOfUnityFinset221 ℓ, v ^ (ℓ + 1) = v := by
    intro v hv
    rw [mem_rootsOfUnityFinset221_iff hℓ0] at hv
    rw [pow_succ, hv, one_mul]
  have ht2 : ∀ v ∈ rootsOfUnityFinset221 ℓ, (v ^ ((ℓ + 1) / 2)) ^ 2 = v := by
    intro v hv
    rw [← pow_mul, show (ℓ + 1) / 2 * 2 = ℓ + 1 by omega]
    exact hpow v hv
  have h2t' : ∀ v ∈ rootsOfUnityFinset221 ℓ, (v ^ 2) ^ ((ℓ + 1) / 2) = v := by
    intro v hv
    rw [← pow_mul, h2t]
    exact hpow v hv
  have hmem : ∀ v ∈ rootsOfUnityFinset221 ℓ, v ^ ((ℓ + 1) / 2) ∈ rootsOfUnityFinset221 ℓ := by
    intro v hv
    rw [mem_rootsOfUnityFinset221_iff hℓ0] at hv ⊢
    rw [← pow_mul, mul_comm ((ℓ + 1) / 2) ℓ, pow_mul, hv, one_pow]
  have hmem2 : ∀ v ∈ rootsOfUnityFinset221 ℓ, v ^ 2 ∈ rootsOfUnityFinset221 ℓ := by
    intro v hv
    rw [mem_rootsOfUnityFinset221_iff hℓ0] at hv ⊢
    rw [← pow_mul, mul_comm 2 ℓ, pow_mul, hv, one_pow]
  exact (Finset.sum_nbij' (s := rootsOfUnityFinset221 ℓ) (t := rootsOfUnityFinset221 ℓ)
    (i := fun v => v ^ ((ℓ + 1) / 2)) (j := fun v => v ^ 2) hmem hmem2
    ht2 h2t' (fun _ _ => rfl)).symm

/-- Completing the square for a pair: `(x−c)² + (y−c)² =
½((x+y)−2c)² + ½(x−y)²`. -/
private theorem pair_sq_eq_half_add_half {x y c : ℝ} :
    (x - c) ^ 2 + (y - c) ^ 2 = (1 / 2) * ((x + y) - 2 * c) ^ 2 + (1 / 2) * (x - y) ^ 2 := by
  ring

/-! ### 3.2 Square roots in `μ_ℓ`, filter splitting, and the pair identity -/

/-- The square root `v^{(ℓ+1)/2}` of `v ∈ μ_ℓ` stays in `μ_ℓ` (odd `ℓ`). -/
private theorem sqrt_mem_muL {ℓ : ℕ} (hodd : Odd ℓ) {v : ℂ}
    (hv : v ∈ rootsOfUnityFinset221 ℓ) : v ^ ((ℓ + 1) / 2) ∈ rootsOfUnityFinset221 ℓ := by
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hodd
    omega
  rw [mem_rootsOfUnityFinset221_iff hℓ0] at hv ⊢
  rw [← pow_mul, mul_comm ((ℓ + 1) / 2) ℓ, pow_mul, hv, one_pow]

/-- `(v^{(ℓ+1)/2})² = v` for `v ∈ μ_ℓ` (odd `ℓ`). -/
private theorem sqrt_sq {ℓ : ℕ} (hodd : Odd ℓ) {v : ℂ}
    (hv : v ∈ rootsOfUnityFinset221 ℓ) : (v ^ ((ℓ + 1) / 2)) ^ 2 = v := by
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hodd
    omega
  rw [← pow_mul, show (ℓ + 1) / 2 * 2 = ℓ + 1 by
    obtain ⟨m, hm⟩ := hodd
    omega, pow_succ]
  rw [mem_rootsOfUnityFinset221_iff hℓ0] at hv
  rw [hv, one_mul]

/-- `v^{(ℓ+1)/2} ≠ −v^{(ℓ+1)/2}` for `v ∈ μ_ℓ` (odd `ℓ`). -/
private theorem sqrt_ne_neg_sqrt {ℓ : ℕ} (hodd : Odd ℓ) {v : ℂ}
    (hv : v ∈ rootsOfUnityFinset221 ℓ) : v ^ ((ℓ + 1) / 2) ≠ -(v ^ ((ℓ + 1) / 2)) := by
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hodd
    omega
  have hw1 : (v ^ ((ℓ + 1) / 2)) ^ ℓ = 1 :=
    pow_eq_one_of_mem_rootsOfUnityFinset221 (sqrt_mem_muL hodd hv)
  intro h
  have h2 : (2 : ℂ) * v ^ ((ℓ + 1) / 2) = 0 := by
    linear_combination (norm := ring_nf) h
  have h0 : v ^ ((ℓ + 1) / 2) = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [h0, zero_pow hℓ0] at hw1
  exact zero_ne_one hw1

/-- The fibre `z² = v` splits as `z = ±√v` (odd `ℓ`). -/
private theorem filter_sq_eq_union {ℓ : ℕ} (hodd : Odd ℓ)
    {z : ℕ → ℕ → ℤ → ℂ} {X : ℕ} {a : ℤ} {E : Finset ℕ} {v : ℂ}
    (hv : v ∈ rootsOfUnityFinset221 ℓ) :
    (apFinset169 X ℓ E).filter (fun p => (z p ℓ a) ^ 2 = v) =
      (apFinset169 X ℓ E).filter (fun p => z p ℓ a = v ^ ((ℓ + 1) / 2)) ∪
        (apFinset169 X ℓ E).filter (fun p => z p ℓ a = -(v ^ ((ℓ + 1) / 2))) := by
  ext p
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hs⟩
    have hsq : (z p ℓ a) ^ 2 = (v ^ ((ℓ + 1) / 2)) ^ 2 := by
      rw [sqrt_sq hodd hv]
      exact hs
    rcases (Commute.all (z p ℓ a) (v ^ ((ℓ + 1) / 2))).sq_eq_sq_iff_eq_or_eq_neg.mp hsq with
      h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, by rw [h, sqrt_sq hodd hv]⟩
    · exact ⟨hp, by rw [h, neg_sq, sqrt_sq hodd hv]⟩

/-- The two filters `z = √v` and `z = −√v` are disjoint. -/
private theorem disjoint_filter_sqrt {ℓ : ℕ} (hodd : Odd ℓ)
    {z : ℕ → ℕ → ℤ → ℂ} {X : ℕ} {a : ℤ} {E : Finset ℕ} {v : ℂ}
    (hv : v ∈ rootsOfUnityFinset221 ℓ) :
    Disjoint ((apFinset169 X ℓ E).filter (fun p => z p ℓ a = v ^ ((ℓ + 1) / 2)))
      ((apFinset169 X ℓ E).filter (fun p => z p ℓ a = -(v ^ ((ℓ + 1) / 2)))) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_filter] at hp1 hp2
  exact sqrt_ne_neg_sqrt hodd hv (hp1.2.symm.trans hp2.2)

/-- The `μ_ℓ` class count of `z²` is the sum of the two `±√v` class counts. -/
private theorem residueCount221_sqVal_eq_add {ℓ : ℕ} (hodd : Odd ℓ)
    {z : ℕ → ℕ → ℤ → ℂ} {X : ℕ} {a : ℤ} {E : Finset ℕ} {v : ℂ}
    (hv : v ∈ rootsOfUnityFinset221 ℓ) :
    residueCount221 (kummerSqVal z) X ℓ a E v =
      residueCount221 z X ℓ a E (v ^ ((ℓ + 1) / 2)) +
        residueCount221 z X ℓ a E (-(v ^ ((ℓ + 1) / 2))) := by
  unfold residueCount221 kummerSqVal
  rw [filter_sq_eq_union hodd hv, Finset.card_union_of_disjoint (disjoint_filter_sqrt hodd hv)]
  push_cast
  ring

/-- The sign fibre sum is the difference of the `±√v` class counts. -/
private theorem signFibre237_eq_sub {ℓ : ℕ} (hodd : Odd ℓ)
    {z : ℕ → ℕ → ℤ → ℂ} {X : ℕ} {a : ℤ} {E : Finset ℕ} {v : ℂ}
    (hv : v ∈ rootsOfUnityFinset221 ℓ) :
    signFibre237 z X ℓ a E v =
      residueCount221 z X ℓ a E (v ^ ((ℓ + 1) / 2)) -
        residueCount221 z X ℓ a E (-(v ^ ((ℓ + 1) / 2))) := by
  unfold signFibre237 residueCount221
  rw [filter_sq_eq_union hodd hv, Finset.sum_union (disjoint_filter_sqrt hodd hv)]
  have h1 : ∀ p ∈ (apFinset169 X ℓ E).filter (fun p => z p ℓ a = v ^ ((ℓ + 1) / 2)),
      kummerSign237 z p ℓ a = 1 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    unfold kummerSign237
    rw [hp.2, ite_eq_left (pow_eq_one_of_mem_rootsOfUnityFinset221 (sqrt_mem_muL hodd hv))]
  have h2 : ∀ p ∈ (apFinset169 X ℓ E).filter (fun p => z p ℓ a = -(v ^ ((ℓ + 1) / 2))),
      kummerSign237 z p ℓ a = -1 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    unfold kummerSign237
    rw [hp.2, ite_eq_right ?_]
    intro h
    rw [hodd.neg_pow,
      pow_eq_one_of_mem_rootsOfUnityFinset221 (sqrt_mem_muL hodd hv)] at h
    norm_num at h
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const]
  simp
  ring

/-- **Second exact identity (memo (K2)):**
`2χ²_{2ℓ} = χ²_{μ_ℓ}(z²) + ∑_v S_v²`, where `S_v` is the sign fibre sum
over `z² = v`. -/
theorem two_mul_chiSq221_eq_chiSqMuL_add_signFibreSq
    {ℓ : ℕ} (hℓp : ℓ.Prime) (h2 : ℓ ≠ 2)
    {z : ℕ → ℕ → ℤ → ℂ} {X : ℕ} {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    2 * chiSq221 z X ℓ a E =
      chiSqMuL226 (kummerSqVal z) X ℓ a E +
        ∑ v ∈ rootsOfUnityFinset221 ℓ, (signFibre237 z X ℓ a E v) ^ 2 := by
  have hodd : Odd ℓ := (hℓp.eq_two_or_odd').resolve_left h2
  have hℓ0 : ℓ ≠ 0 := hℓp.pos.ne'
  have hzmem := hz
  set N : ℝ := ((apFinset169 X ℓ E).card : ℝ) with hN
  set c : ℝ := N / (2 * (ℓ : ℝ)) with hc
  have hc2 : 2 * c = N / (ℓ : ℝ) := by
    rw [hc]
    field_simp
  have hchi : chiSq221 z X ℓ a E =
      ∑ v ∈ rootsOfUnityFinset221 ℓ,
        ((residueCount221 z X ℓ a E v - c) ^ 2 +
          (residueCount221 z X ℓ a E (-v) - c) ^ 2) := by
    unfold chiSq221
    exact sum_two_mul_eq_sum_add_neg hodd
      (fun w => (residueCount221 z X ℓ a E w - c) ^ 2)
  have hreindex : (∑ v ∈ rootsOfUnityFinset221 ℓ,
        ((residueCount221 z X ℓ a E v - c) ^ 2 +
          (residueCount221 z X ℓ a E (-v) - c) ^ 2)) =
      ∑ v ∈ rootsOfUnityFinset221 ℓ,
        ((residueCount221 z X ℓ a E (v ^ ((ℓ + 1) / 2)) - c) ^ 2 +
          (residueCount221 z X ℓ a E (-(v ^ ((ℓ + 1) / 2))) - c) ^ 2) :=
    sum_muL_eq_sum_sqrt hodd
      (fun w => (residueCount221 z X ℓ a E w - c) ^ 2 +
        (residueCount221 z X ℓ a E (-w) - c) ^ 2)
  have hpair : ∀ v ∈ rootsOfUnityFinset221 ℓ,
      ((residueCount221 z X ℓ a E (v ^ ((ℓ + 1) / 2)) - c) ^ 2 +
        (residueCount221 z X ℓ a E (-(v ^ ((ℓ + 1) / 2))) - c) ^ 2) =
      (1 / 2) * (residueCount221 (kummerSqVal z) X ℓ a E v - N / (ℓ : ℝ)) ^ 2 +
        (1 / 2) * (signFibre237 z X ℓ a E v) ^ 2 := by
    intro v hv
    have hM := residueCount221_sqVal_eq_add (z := z) (X := X) (a := a) (E := E) hodd hv
    have hS := signFibre237_eq_sub (z := z) (X := X) (a := a) (E := E) hodd hv
    rw [pair_sq_eq_half_add_half]
    rw [← hM, ← hS, hc2]
  calc 2 * chiSq221 z X ℓ a E
      = 2 * ∑ v ∈ rootsOfUnityFinset221 ℓ,
          ((residueCount221 z X ℓ a E v - c) ^ 2 +
            (residueCount221 z X ℓ a E (-v) - c) ^ 2) := by rw [hchi]
    _ = 2 * ∑ v ∈ rootsOfUnityFinset221 ℓ,
          ((residueCount221 z X ℓ a E (v ^ ((ℓ + 1) / 2)) - c) ^ 2 +
            (residueCount221 z X ℓ a E (-(v ^ ((ℓ + 1) / 2))) - c) ^ 2) := by
        rw [hreindex]
    _ = ∑ v ∈ rootsOfUnityFinset221 ℓ,
          2 * ((residueCount221 z X ℓ a E (v ^ ((ℓ + 1) / 2)) - c) ^ 2 +
            (residueCount221 z X ℓ a E (-(v ^ ((ℓ + 1) / 2))) - c) ^ 2) := by
        rw [Finset.mul_sum]
    _ = ∑ v ∈ rootsOfUnityFinset221 ℓ,
          ((residueCount221 (kummerSqVal z) X ℓ a E v - N / (ℓ : ℝ)) ^ 2 +
            (signFibre237 z X ℓ a E v) ^ 2) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [hpair v hv]
        ring
    _ = chiSqMuL226 (kummerSqVal z) X ℓ a E +
          ∑ v ∈ rootsOfUnityFinset221 ℓ, (signFibre237 z X ℓ a E v) ^ 2 := by
        rw [Finset.sum_add_distrib]
        rfl

end ProofGen.Erdos479
