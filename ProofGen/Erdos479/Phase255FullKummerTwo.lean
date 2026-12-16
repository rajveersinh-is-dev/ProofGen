module

public import ProofGen.Erdos479.Phase249KummerTwo
public import ProofGen.Erdos479.Phase249SectorTwo
public import ProofGen.Erdos479.Phase240K2MNArith
public import ProofGen.Erdos479.Phase75Delta
public import ProofGen.Erdos479.Phase250Orbit1D
public import ProofGen.Erdos479.Phase169AvgCheb

/-!
# Erdős Problem 479: Phase 255 — weighted 2-D orbit + scalar AP interface

Implementation of `research/wave14/WALL_BASE2E_ROUND2.md` §3: the conditional
reduction
`HrAll k → OrbitTwoLogFiveWeighted k → APLevelDevTwo k → FullKummerRemainderTwo k`,
together with the finite core (diagonal and axis finrank lemmas under `HrAll`,
axis level-count marginal identities, the marginal Cauchy–Schwarz
inequalities, the weighted-orbit summation helper, and the scalar-AP-to-centre-gap
conversion).

## Corrections relative to the §3 skeleton

* The axis level counts `levelCountTwo k X ℓ 1` and `levelCountTwo k X 1 ℓ`
  are *not* the full AP count: `levelCountTwo k X ℓ 1` additionally requires
  `(2 : ZMod p) ^ ((p - 1) / ℓ) = 1`, and `levelCountTwo k X 1 ℓ` additionally
  requires `(k : ZMod p) ^ ((p - 1) / ℓ) = 1`.  Only the exponent-denominator
  `1` factors (`(k)^{p-1} = 1` resp. `2^{p-1} = 1`) are automatic by Fermat.
  The correct marginal identities are therefore
  `levelCountTwo_axis_left_eq_card_filter` /
  `levelCountTwo_axis_right_eq_card_filter` (filtered AP counts), and the orbit
  sums are the `first-coordinate = 1` resp. `second-coordinate = 1` slices
  (`levelCountTwo_axis_left_eq_orbitCount2D_sum`,
  `levelCountTwo_axis_right_eq_orbitCount2D_sum`).
* The marginal Cauchy–Schwarz bounds
  `sq_axisDev2D_left_le_ell_mul_orbitWeighted2D` /
  `sq_axisDev2D_right_le_ell_mul_orbitWeighted2D` are proved exactly as in the
  skeleton: for prime `ℓ ≥ 3`, the two-term slice deviation `(A + B)` obeys
  `(A + B)² ≤ ℓ (A² + B²/(ℓ-1)) ≤ ℓ · orbitWeighted2D`.

Erdős 479 remains **OPEN**: the two analytic inputs `OrbitTwoLogFiveWeighted`
and `APLevelDevTwo` are not proved here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

set_option linter.style.haveILetI false

/-! ## 1. New hypotheses -/

/-- **Single weighted 2-D orbit hypothesis.**  Controls the diagonal and both
axis orbit deviations by the marginal inequalities below.  (Strictly stronger
than wave 13's unweighted `OrbitTwoLogFive` by the factor `ℓ` per level.) -/
def OrbitTwoLogFiveWeighted (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **Single scalar AP discrepancy** (weight `1/ℓ`, no `finrank` in the
statement).  Under `HrAll` its sum controls the diagonal AP centre gap (`ℓ⁻²`)
and BOTH axis AP centre gaps (`ℓ⁻¹` each). -/
def APLevelDevTwo (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      (1 / (ℓ : ℝ)) *
        |((apFinsetTwo X ℓ k).card : ℝ) -
          (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)|) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-! ## 2. Degree normalisations under `HrAll` -/

/-- `HrAll k` forces `k ≠ 0`. -/
theorem ne_zero_of_hrAll {k : ℤ} (h : HrAll k) : k ≠ 0 := by
  intro hk
  obtain ⟨r₀, -, -, hr⟩ := h 3 (by norm_num) (by norm_num)
  refine hr ?_
  rw [hk]
  simp [padicValRat.zero]

/-- Standalone diagonal finrank under `HrAll`: `[K2MN ℓ ℓ k : ℚ] = ℓ²(ℓ−1)`. -/
theorem finrank_K2MN_diag_of_hrAll {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hHr : HrAll k) :
    Module.finrank ℚ (K2MN ℓ ℓ k) = ℓ ^ 2 * (ℓ - 1) := by
  have hk : k ≠ 0 := ne_zero_of_hrAll hHr
  have hℓ0 : ℓ ≠ 0 := hℓp.pos.ne'
  have hℓ2 : ℓ ≠ 2 := by omega
  have h2l : ¬ 2 ∣ ℓ := by
    intro hd
    rcases (Nat.dvd_prime hℓp).mp hd with h1 | hp
    · norm_num at h1
    · exact hℓ2 hp.symm
  have hsq : Squarefree ℓ := hℓp.squarefree
  have hoddPart : oddPart ℓ = ℓ := oddPart_eq_self_of_odd (hℓp.odd_of_ne_two hℓ2)
  have htot : ℓ.totient = ℓ - 1 := Nat.totient_prime hℓp
  letI : NumberField (Fcyc2 ℓ ℓ k) := numberField_fcyc2 hℓ0 hℓ0 k
  letI : NumberField (K2MN ℓ ℓ k) := numberField_K2MN hℓ0 hℓ0 hk
  have hfr := finrank_K2MN_eq_arithTwo240 hℓ0 hℓ0 hsq hsq hk
    (hr_of_HrAll hHr ℓ ℓ)
  rw [d2arithTwo_odd_odd h2l h2l, Nat.lcm_self, Nat.gcd_self, htot, hoddPart,
    mul_one] at hfr
  rw [hfr]
  ring

/-- Standalone `2`-axis finrank under `HrAll`: `[K2MN ℓ 1 k : ℚ] = ℓ(ℓ−1)`. -/
theorem finrank_K2MN_axis_left_of_hrAll {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hHr : HrAll k) :
    Module.finrank ℚ (K2MN ℓ 1 k) = ℓ * (ℓ - 1) := by
  have hk : k ≠ 0 := ne_zero_of_hrAll hHr
  have hℓ0 : ℓ ≠ 0 := hℓp.pos.ne'
  have hℓ2 : ℓ ≠ 2 := by omega
  have h2l : ¬ 2 ∣ ℓ := by
    intro hd
    rcases (Nat.dvd_prime hℓp).mp hd with h1 | hp
    · norm_num at h1
    · exact hℓ2 hp.symm
  have hsq : Squarefree ℓ := hℓp.squarefree
  have hoddPart : oddPart ℓ = ℓ := oddPart_eq_self_of_odd (hℓp.odd_of_ne_two hℓ2)
  have htot : ℓ.totient = ℓ - 1 := Nat.totient_prime hℓp
  letI : NumberField (Fcyc2 ℓ 1 k) := numberField_fcyc2 hℓ0 (by norm_num) k
  letI : NumberField (K2MN ℓ 1 k) := numberField_K2MN hℓ0 (by norm_num) hk
  have hfr := finrank_K2MN_eq_arithTwo240 hℓ0 (by norm_num) hsq squarefree_one hk
    (hr_of_HrAll hHr ℓ 1)
  rw [d2arithTwo_odd_odd h2l (by norm_num : ¬ 2 ∣ 1), mul_one, Nat.lcm_one_right,
    Nat.gcd_one_right, htot, hoddPart, oddPart_one] at hfr
  rw [hfr, Nat.mul_one]
  exact Nat.mul_comm _ _

/-- Standalone `k`-axis finrank under `HrAll`: `[K2MN 1 ℓ k : ℚ] = ℓ(ℓ−1)`. -/
theorem finrank_K2MN_axis_right_of_hrAll {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hHr : HrAll k) :
    Module.finrank ℚ (K2MN 1 ℓ k) = ℓ * (ℓ - 1) := by
  have hk : k ≠ 0 := ne_zero_of_hrAll hHr
  have hℓ0 : ℓ ≠ 0 := hℓp.pos.ne'
  have hℓ2 : ℓ ≠ 2 := by omega
  have h2l : ¬ 2 ∣ ℓ := by
    intro hd
    rcases (Nat.dvd_prime hℓp).mp hd with h1 | hp
    · norm_num at h1
    · exact hℓ2 hp.symm
  have hsq : Squarefree ℓ := hℓp.squarefree
  have hoddPart : oddPart ℓ = ℓ := oddPart_eq_self_of_odd (hℓp.odd_of_ne_two hℓ2)
  have htot : ℓ.totient = ℓ - 1 := Nat.totient_prime hℓp
  letI : NumberField (Fcyc2 1 ℓ k) := numberField_fcyc2 (by norm_num) hℓ0 k
  letI : NumberField (K2MN 1 ℓ k) := numberField_K2MN (by norm_num) hℓ0 hk
  have hfr := finrank_K2MN_eq_arithTwo240 (by norm_num) hℓ0 squarefree_one hsq hk
    (hr_of_HrAll hHr 1 ℓ)
  rw [d2arithTwo_odd_odd (by norm_num : ¬ 2 ∣ 1) h2l, mul_one, Nat.lcm_one_left,
    Nat.gcd_one_left, htot, hoddPart, oddPart_one] at hfr
  rw [hfr, Nat.mul_one]
  exact Nat.mul_comm _ _

/-! ## 3. Base-2 character values on the AP finset -/

/-- On the base-2 AP finset, both base-2 character values are `ℓ`-th roots of
unity. -/
private theorem powResidueValTwo_pow_eq_one_of_mem_ap {X ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} {p : ℕ} (hp : p ∈ apFinsetTwo X ℓ k) :
    powResidueValTwo p ℓ 2 ^ ℓ = 1 ∧ powResidueValTwo p ℓ k ^ ℓ = 1 := by
  obtain ⟨hp3, -, hpp, hp2k, hdvd⟩ := mem_apFinsetTwo.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd2
      have := Nat.le_of_dvd (by norm_num) hd2
      omega
    simpa using h
  have hkne : (k : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0
    exact hp2k (dvd_mul_of_dvd_right hd 2)
  exact ⟨(powResidueValTwo_spec p ℓ 2 hℓp.pos hpp hdvd h2ne).1,
    (powResidueValTwo_spec p ℓ k hℓp.pos hpp hdvd hkne).1⟩

/-! ## 4. Axis level counts -/

/-- **Left axis level count is a filtered AP count**:
`levelCountTwo k X ℓ 1` counts the primes of `apFinsetTwo X ℓ k` with
`powResidueValTwo p ℓ 2 = 1` (the `(1, ·)` slice). -/
theorem levelCountTwo_axis_left_eq_card_filter {X ℓ : ℕ} (hℓp : ℓ.Prime) (_h3 : 3 ≤ ℓ)
    {k : ℤ} :
    levelCountTwo k X ℓ 1 =
      ((apFinsetTwo X ℓ k).filter (fun p => powResidueValTwo p ℓ 2 = 1)).card := by
  have hℓ0 : 0 < ℓ := hℓp.pos
  unfold levelCountTwo apFinsetTwo
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_Icc] at hp
  obtain ⟨hp3, -⟩ := hp
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd2
      have := Nat.le_of_dvd (by norm_num) hd2
      omega
    simpa using h
  have h2ne' : (2 : ZMod p) ≠ 0 := by simpa using h2ne
  constructor
  · rintro ⟨hpp, hdvd, -, h2, hk⟩
    have : Fact p.Prime := ⟨hpp⟩
    have hkne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hmpos : (p - 1) / 1 ≠ 0 := by
        have := hpp.two_le
        omega
      rw [h0, zero_pow hmpos] at hk
      exact zero_ne_one hk
    have hp2k : ¬ (p : ℤ) ∣ 2 * k := by
      intro hd
      have h0 : ((2 * k : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * k) p).mpr hd
      push_cast at h0
      exact mul_ne_zero h2ne' hkne h0
    refine ⟨⟨hpp, hp2k, hdvd⟩, ?_⟩
    have h2' : ((2 : ℤ) : ZMod p) ^ ((p - 1) / ℓ) = 1 := by simpa using h2
    exact (powResidueValTwo_spec p ℓ 2 hℓ0 hpp hdvd h2ne).2.mpr h2'
  · rintro ⟨⟨hpp, hp2k, hdvd⟩, hz1⟩
    have : Fact p.Prime := ⟨hpp⟩
    have hkne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0
      exact hp2k (dvd_mul_of_dvd_right hd 2)
    have h2 : (2 : ZMod p) ^ ((p - 1) / ℓ) = 1 := by
      have hspec := (powResidueValTwo_spec p ℓ 2 hℓ0 hpp hdvd h2ne).2.mp hz1
      simpa using hspec
    have hk1 : (k : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hkne
    refine ⟨hpp, hdvd, one_dvd _, h2, ?_⟩
    simpa using hk1

/-- **Right axis level count is a filtered AP count**:
`levelCountTwo k X 1 ℓ` counts the primes of `apFinsetTwo X ℓ k` with
`powResidueValTwo p ℓ k = 1` (the `(·, 1)` slice). -/
theorem levelCountTwo_axis_right_eq_card_filter {X ℓ : ℕ} (hℓp : ℓ.Prime) (_h3 : 3 ≤ ℓ)
    {k : ℤ} :
    levelCountTwo k X 1 ℓ =
      ((apFinsetTwo X ℓ k).filter (fun p => powResidueValTwo p ℓ k = 1)).card := by
  have hℓ0 : 0 < ℓ := hℓp.pos
  unfold levelCountTwo apFinsetTwo
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_Icc] at hp
  obtain ⟨hp3, -⟩ := hp
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd2
      have := Nat.le_of_dvd (by norm_num) hd2
      omega
    simpa using h
  have h2ne' : (2 : ZMod p) ≠ 0 := by simpa using h2ne
  constructor
  · rintro ⟨hpp, -, hdvd, h2, hk⟩
    have : Fact p.Prime := ⟨hpp⟩
    have hkne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hmpos : 0 < (p - 1) / ℓ :=
        Nat.div_pos (Nat.le_of_dvd (by have := hpp.two_le; omega) hdvd) hℓ0
      rw [h0, zero_pow hmpos.ne'] at hk
      exact zero_ne_one hk
    have hp2k : ¬ (p : ℤ) ∣ 2 * k := by
      intro hd
      have h0 : ((2 * k : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * k) p).mpr hd
      push_cast at h0
      exact mul_ne_zero h2ne' hkne h0
    refine ⟨⟨hpp, hp2k, hdvd⟩, ?_⟩
    have hk' : ((k : ℤ) : ZMod p) ^ ((p - 1) / ℓ) = 1 := by simpa using hk
    exact (powResidueValTwo_spec p ℓ k hℓ0 hpp hdvd hkne).2.mpr hk'
  · rintro ⟨⟨hpp, hp2k, hdvd⟩, hzk⟩
    have : Fact p.Prime := ⟨hpp⟩
    have hkne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0
      exact hp2k (dvd_mul_of_dvd_right hd 2)
    have hk : (k : ZMod p) ^ ((p - 1) / ℓ) = 1 := by
      have hspec := (powResidueValTwo_spec p ℓ k hℓ0 hpp hdvd hkne).2.mp hzk
      simpa using hspec
    have h2 : (2 : ZMod p) ^ ((p - 1) / 1) = 1 := by
      have hfer := ZMod.pow_card_sub_one_eq_one h2ne'
      simpa using hfer
    refine ⟨hpp, one_dvd _, hdvd, h2, hk⟩

/-! ## 5. Axis level counts as orbit slices -/

/-- **Left axis level count is the sum of the `d₁ = 1` orbit slice**:
`levelCountTwo k X ℓ 1 = ∑_{d₂ ∣ ℓ} orbitCount2D … 1 d₂`. -/
theorem levelCountTwo_axis_left_eq_orbitCount2D_sum {X ℓ : ℕ}
    (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    (levelCountTwo k X ℓ 1 : ℝ) =
      ∑ d₂ ∈ ℓ.divisors,
        orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 d₂ := by
  have hm : ℓ ≠ 0 := hℓp.pos.ne'
  rw [levelCountTwo_axis_left_eq_card_filter hℓp h3]
  set S : Finset ℕ :=
    (apFinsetTwo X ℓ k).filter (fun p => powResidueValTwo p ℓ 2 = 1) with hSdef
  have hmaps : ∀ p ∈ S,
      (powResidueValTwo p ℓ 2, powResidueValTwo p ℓ k) ∈
        ({1} : Finset ℂ) ×ˢ rootsOfUnityFinset221 ℓ := by
    intro p hp
    rw [hSdef, Finset.mem_filter] at hp
    obtain ⟨hpAP, hp1⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hp1,
      mem_rootsOfUnityFinset221 hm (powResidueValTwo_pow_eq_one_of_mem_ap hℓp hpAP).2⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib_eq : ∀ v ∈ ({1} : Finset ℂ) ×ˢ rootsOfUnityFinset221 ℓ,
      S.filter (fun p => (powResidueValTwo p ℓ 2, powResidueValTwo p ℓ k) = v) =
      (apFinsetTwo X ℓ k).filter
        (fun p => (powResidueValTwo p ℓ 2, powResidueValTwo p ℓ k) = v) := by
    intro v hv
    rw [Finset.mem_product, Finset.mem_singleton] at hv
    obtain ⟨hv1, -⟩ := hv
    ext p
    rw [hSdef]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, -⟩, hf⟩
      exact ⟨hp, hf⟩
    · rintro ⟨hp, hf⟩
      refine ⟨⟨hp, ?_⟩, hf⟩
      rw [show powResidueValTwo p ℓ 2 = v.1 from congrArg Prod.fst hf, hv1]
  have hcast : (S.card : ℝ) =
      ∑ v ∈ ({1} : Finset ℂ) ×ˢ rootsOfUnityFinset221 ℓ,
        residueCount2D powResidueValTwo powResidueValTwo X ℓ k v := by
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hfib_eq v hv]
    rfl
  calc (S.card : ℝ)
      = ∑ v ∈ ({1} : Finset ℂ) ×ˢ rootsOfUnityFinset221 ℓ,
          residueCount2D powResidueValTwo powResidueValTwo X ℓ k v := hcast
    _ = ∑ d₂ ∈ ℓ.divisors,
          ∑ v ∈ ({1} : Finset ℂ) ×ˢ
              ((rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d₂)),
            residueCount2D powResidueValTwo powResidueValTwo X ℓ k v := by
        have hmaps2 : ∀ v ∈ ({1} : Finset ℂ) ×ˢ rootsOfUnityFinset221 ℓ,
            orderOf v.2 ∈ ℓ.divisors := by
          intro v hv
          rw [Finset.mem_product] at hv
          exact Nat.mem_divisors.mpr
            ⟨orderOf_dvd_of_pow_eq_one (pow_eq_one_of_mem_rootsOfUnityFinset221 hv.2), hm⟩
        have h := Finset.sum_fiberwise_of_maps_to
            (s := ({1} : Finset ℂ) ×ˢ rootsOfUnityFinset221 ℓ)
            (g := fun v : ℂ × ℂ => orderOf v.2) hmaps2
            (fun v => residueCount2D powResidueValTwo powResidueValTwo X ℓ k v)
        rw [← h]
        apply Finset.sum_congr rfl
        intro d₂ _
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
        tauto
    _ = ∑ d₂ ∈ ℓ.divisors,
          orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 d₂ := by
        apply Finset.sum_congr rfl
        intro d₂ _
        unfold orbitCount2D
        rw [filter_orderOf_one237 hm]

/-- **Right axis level count is the sum of the `d₂ = 1` orbit slice**:
`levelCountTwo k X 1 ℓ = ∑_{d₁ ∣ ℓ} orbitCount2D … d₁ 1`. -/
theorem levelCountTwo_axis_right_eq_orbitCount2D_sum {X ℓ : ℕ}
    (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    (levelCountTwo k X 1 ℓ : ℝ) =
      ∑ d₁ ∈ ℓ.divisors,
        orbitCount2D powResidueValTwo powResidueValTwo X ℓ k d₁ 1 := by
  have hm : ℓ ≠ 0 := hℓp.pos.ne'
  rw [levelCountTwo_axis_right_eq_card_filter hℓp h3]
  set S : Finset ℕ :=
    (apFinsetTwo X ℓ k).filter (fun p => powResidueValTwo p ℓ k = 1) with hSdef
  have hmaps : ∀ p ∈ S,
      (powResidueValTwo p ℓ 2, powResidueValTwo p ℓ k) ∈
        rootsOfUnityFinset221 ℓ ×ˢ ({1} : Finset ℂ) := by
    intro p hp
    rw [hSdef, Finset.mem_filter] at hp
    obtain ⟨hpAP, hp1⟩ := hp
    exact Finset.mem_product.mpr
      ⟨mem_rootsOfUnityFinset221 hm (powResidueValTwo_pow_eq_one_of_mem_ap hℓp hpAP).1,
        Finset.mem_singleton.mpr hp1⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib_eq : ∀ v ∈ rootsOfUnityFinset221 ℓ ×ˢ ({1} : Finset ℂ),
      S.filter (fun p => (powResidueValTwo p ℓ 2, powResidueValTwo p ℓ k) = v) =
      (apFinsetTwo X ℓ k).filter
        (fun p => (powResidueValTwo p ℓ 2, powResidueValTwo p ℓ k) = v) := by
    intro v hv
    rw [Finset.mem_product, Finset.mem_singleton] at hv
    obtain ⟨-, hv2⟩ := hv
    ext p
    rw [hSdef]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, -⟩, hf⟩
      exact ⟨hp, hf⟩
    · rintro ⟨hp, hf⟩
      refine ⟨⟨hp, ?_⟩, hf⟩
      rw [show powResidueValTwo p ℓ k = v.2 from congrArg Prod.snd hf, hv2]
  have hcast : (S.card : ℝ) =
      ∑ v ∈ rootsOfUnityFinset221 ℓ ×ˢ ({1} : Finset ℂ),
        residueCount2D powResidueValTwo powResidueValTwo X ℓ k v := by
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hfib_eq v hv]
    rfl
  calc (S.card : ℝ)
      = ∑ v ∈ rootsOfUnityFinset221 ℓ ×ˢ ({1} : Finset ℂ),
          residueCount2D powResidueValTwo powResidueValTwo X ℓ k v := hcast
    _ = ∑ d₁ ∈ ℓ.divisors,
          ∑ v ∈ ((rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d₁)) ×ˢ
              ({1} : Finset ℂ),
            residueCount2D powResidueValTwo powResidueValTwo X ℓ k v := by
        have hmaps2 : ∀ v ∈ rootsOfUnityFinset221 ℓ ×ˢ ({1} : Finset ℂ),
            orderOf v.1 ∈ ℓ.divisors := by
          intro v hv
          rw [Finset.mem_product] at hv
          exact Nat.mem_divisors.mpr
            ⟨orderOf_dvd_of_pow_eq_one (pow_eq_one_of_mem_rootsOfUnityFinset221 hv.1), hm⟩
        have h := Finset.sum_fiberwise_of_maps_to
            (s := rootsOfUnityFinset221 ℓ ×ˢ ({1} : Finset ℂ))
            (g := fun v : ℂ × ℂ => orderOf v.1) hmaps2
            (fun v => residueCount2D powResidueValTwo powResidueValTwo X ℓ k v)
        rw [← h]
        apply Finset.sum_congr rfl
        intro d₁ _
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
        tauto
    _ = ∑ d₁ ∈ ℓ.divisors,
          orbitCount2D powResidueValTwo powResidueValTwo X ℓ k d₁ 1 := by
        apply Finset.sum_congr rfl
        intro d₁ _
        unfold orbitCount2D
        rw [filter_orderOf_one237 hm]


/-! ## 6. Marginal Cauchy–Schwarz inequalities -/

/-- Elementary two-term quadratic inequality: for `ℓ > 1`,
`(A + B)² ≤ ℓ·(A² + B²/(ℓ−1))`. -/
private theorem quad_ineq_axis {l A B : ℝ} (hl1 : 1 < l) :
    (A + B) ^ 2 ≤ l * (A ^ 2 + B ^ 2 / (l - 1)) := by
  have hl1ne : l - 1 ≠ 0 := by linarith
  have hnn : 0 ≤ (l - 1) * (A - B / (l - 1)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hid : l * (A ^ 2 + B ^ 2 / (l - 1)) - (A + B) ^ 2 =
      (l - 1) * (A - B / (l - 1)) ^ 2 := by
    field_simp
    ring
  linarith

/-- **Marginal Cauchy–Schwarz inequality (left axis)**:
`(levelCountTwo k X ℓ 1 − N/ℓ)² ≤ ℓ · orbitWeighted2D`. -/
theorem sq_axisDev2D_left_le_ell_mul_orbitWeighted2D {X ℓ : ℕ}
    (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    ((levelCountTwo k X ℓ 1 : ℝ) -
        ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) ^ 2 ≤
      (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
  have hm : ℓ ≠ 0 := hℓp.pos.ne'
  have hdiv : ℓ.divisors = {1, ℓ} := hℓp.divisors
  have hl1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hpair : (1 : ℕ) ≠ ℓ := by omega
  set N : ℝ := ((apFinsetTwo X ℓ k).card : ℝ) with hNdef
  set O11 : ℝ := orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 1 with hO11def
  set O1l : ℝ := orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 ℓ with hO1ldef
  set A : ℝ := O11 - N / (ℓ : ℝ) ^ 2 with hAdef
  set B : ℝ := O1l - ((ℓ : ℝ) - 1) * N / (ℓ : ℝ) ^ 2 with hBdef
  have hlevel : (levelCountTwo k X ℓ 1 : ℝ) = O11 + O1l := by
    rw [levelCountTwo_axis_left_eq_orbitCount2D_sum hℓp h3, hdiv,
      Finset.sum_pair hpair]
  have hφ1 : ((Nat.totient 1 * Nat.totient 1 : ℕ) : ℝ) = 1 := by simp
  have hφl : ((Nat.totient 1 * Nat.totient ℓ : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.totient_one, one_mul, Nat.totient_prime hℓp,
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have hslice : A ^ 2 + B ^ 2 / ((ℓ : ℝ) - 1) ≤
      orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
    have hterm_nn : ∀ d₁ d₂ : ℕ, (0 : ℝ) ≤
        (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
          (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k d₁ d₂ -
            ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2 :=
      fun d₁ d₂ => mul_nonneg (by positivity) (sq_nonneg _)
    have hmem1 : (1 : ℕ) ∈ ℓ.divisors := by rw [hdiv]; simp
    have hinner : (∑ d₂ ∈ ℓ.divisors,
          (1 / ((Nat.totient 1 * Nat.totient d₂ : ℕ) : ℝ)) *
            (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 d₂ -
              ((Nat.totient 1 * Nat.totient d₂ : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2) ≤
        orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k :=
      Finset.single_le_sum (f := fun d₁ =>
        ∑ d₂ ∈ ℓ.divisors,
          (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
            (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k d₁ d₂ -
              ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2)
        (fun d₁ _ => Finset.sum_nonneg (fun d₂ _ => hterm_nn d₁ d₂)) hmem1
    rw [hdiv, Finset.sum_pair hpair] at hinner
    have h1 : (1 / ((Nat.totient 1 * Nat.totient 1 : ℕ) : ℝ)) *
          (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 1 -
            ((Nat.totient 1 * Nat.totient 1 : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2 = A ^ 2 := by
      rw [hφ1, hAdef, hO11def]
      norm_num
    have h2 : (1 / ((Nat.totient 1 * Nat.totient ℓ : ℕ) : ℝ)) *
          (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 ℓ -
            ((Nat.totient 1 * Nat.totient ℓ : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2 =
        B ^ 2 / ((ℓ : ℝ) - 1) := by
      rw [hφl, hBdef, hO1ldef]
      have hne : (ℓ : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [h1, h2] at hinner
    exact hinner
  have hAB : A + B = O11 + O1l - N / (ℓ : ℝ) := by
    rw [hAdef, hBdef]
    field_simp
    ring
  have hlpos : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
  calc ((levelCountTwo k X ℓ 1 : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) ^ 2
      = (A + B) ^ 2 := by rw [hlevel, ← hAB]
    _ ≤ (ℓ : ℝ) * (A ^ 2 + B ^ 2 / ((ℓ : ℝ) - 1)) := quad_ineq_axis hl1
    _ ≤ (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k :=
        mul_le_mul_of_nonneg_left hslice hlpos

/-- **Marginal Cauchy–Schwarz inequality (right axis)**:
`(levelCountTwo k X 1 ℓ − N/ℓ)² ≤ ℓ · orbitWeighted2D`. -/
theorem sq_axisDev2D_right_le_ell_mul_orbitWeighted2D {X ℓ : ℕ}
    (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    ((levelCountTwo k X 1 ℓ : ℝ) -
        ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) ^ 2 ≤
      (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
  have hm : ℓ ≠ 0 := hℓp.pos.ne'
  have hdiv : ℓ.divisors = {1, ℓ} := hℓp.divisors
  have hl1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hpair : (1 : ℕ) ≠ ℓ := by omega
  set N : ℝ := ((apFinsetTwo X ℓ k).card : ℝ) with hNdef
  set O11 : ℝ := orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 1 with hO11def
  set Ol1 : ℝ := orbitCount2D powResidueValTwo powResidueValTwo X ℓ k ℓ 1 with hOl1def
  set A : ℝ := O11 - N / (ℓ : ℝ) ^ 2 with hAdef
  set B : ℝ := Ol1 - ((ℓ : ℝ) - 1) * N / (ℓ : ℝ) ^ 2 with hBdef
  have hlevel : (levelCountTwo k X 1 ℓ : ℝ) = O11 + Ol1 := by
    rw [levelCountTwo_axis_right_eq_orbitCount2D_sum hℓp h3, hdiv,
      Finset.sum_pair hpair]
  have hφ1 : ((Nat.totient 1 * Nat.totient 1 : ℕ) : ℝ) = 1 := by simp
  have hφl : ((Nat.totient ℓ * Nat.totient 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.totient_one, mul_one, Nat.totient_prime hℓp,
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have hslice : A ^ 2 + B ^ 2 / ((ℓ : ℝ) - 1) ≤
      orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
    have hterm_nn : ∀ d₁ d₂ : ℕ, (0 : ℝ) ≤
        (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
          (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k d₁ d₂ -
            ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2 :=
      fun d₁ d₂ => mul_nonneg (by positivity) (sq_nonneg _)
    have hmem1 : (1 : ℕ) ∈ ℓ.divisors := by rw [hdiv]; simp
    -- transpose the double sum so the `d₂ = 1` column is an outer summand
    have hswap : orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k =
        ∑ d₂ ∈ ℓ.divisors, ∑ d₁ ∈ ℓ.divisors,
          (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
            (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k d₁ d₂ -
              ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2 := by
      unfold orbitWeighted2D
      exact Finset.sum_comm
    have hinner : (∑ d₁ ∈ ℓ.divisors,
          (1 / ((Nat.totient d₁ * Nat.totient 1 : ℕ) : ℝ)) *
            (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k d₁ 1 -
              ((Nat.totient d₁ * Nat.totient 1 : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2) ≤
        orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
      rw [hswap]
      exact Finset.single_le_sum (f := fun d₂ =>
        ∑ d₁ ∈ ℓ.divisors,
          (1 / ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ)) *
            (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k d₁ d₂ -
              ((Nat.totient d₁ * Nat.totient d₂ : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2)
        (fun d₂ _ => Finset.sum_nonneg (fun d₁ _ => hterm_nn d₁ d₂)) hmem1
    rw [hdiv, Finset.sum_pair hpair] at hinner
    have h1 : (1 / ((Nat.totient 1 * Nat.totient 1 : ℕ) : ℝ)) *
          (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k 1 1 -
            ((Nat.totient 1 * Nat.totient 1 : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2 = A ^ 2 := by
      rw [hφ1, hAdef, hO11def]
      norm_num
    have h2 : (1 / ((Nat.totient ℓ * Nat.totient 1 : ℕ) : ℝ)) *
          (orbitCount2D powResidueValTwo powResidueValTwo X ℓ k ℓ 1 -
            ((Nat.totient ℓ * Nat.totient 1 : ℕ) : ℝ) * N / (ℓ : ℝ) ^ 2) ^ 2 =
        B ^ 2 / ((ℓ : ℝ) - 1) := by
      rw [hφl, hBdef, hOl1def]
      have hne : (ℓ : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [h1, h2] at hinner
    exact hinner
  have hAB : A + B = O11 + Ol1 - N / (ℓ : ℝ) := by
    rw [hAdef, hBdef]
    field_simp
    ring
  have hlpos : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
  calc ((levelCountTwo k X 1 ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) ^ 2
      = (A + B) ^ 2 := by rw [hlevel, ← hAB]
    _ ≤ (ℓ : ℝ) * (A ^ 2 + B ^ 2 / ((ℓ : ℝ) - 1)) := quad_ineq_axis hl1
    _ ≤ (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k :=
        mul_le_mul_of_nonneg_left hslice hlpos

/-! ## 7. Weighted-orbit summation helper -/

/-- Finite Cauchy–Schwarz helper: squared domination by `w` gives an `ℓ¹` bound. -/
private theorem sum_abs_le_sqrt_card_mul_sqrt_sum_of_sq_le {ι : Type*}
    (S : Finset ι) {f w : ι → ℝ}
    (h : ∀ i ∈ S, (f i) ^ 2 ≤ w i) :
    (∑ i ∈ S, |f i|) ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, w i) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) (fun i => |f i|)
  have hsq1 : (∑ i ∈ S, (fun _ : ι => (1 : ℝ)) i ^ 2) = (S.card : ℝ) := by
    simp
  have hsq2 : (∑ i ∈ S, (fun i => |f i|) i ^ 2) = ∑ i ∈ S, (f i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [sq_abs]
  rw [hsq1, hsq2] at hcs
  have hsum : (∑ i ∈ S, |f i|) = ∑ i ∈ S, (fun _ : ι => (1 : ℝ)) i * |f i| := by
    simp
  rw [hsum]
  refine le_trans hcs ?_
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  exact Finset.sum_le_sum h

/-- Weighted-orbit summation bound for any sequence `f` with
`f(ℓ)^2 ≤ ℓ · orbitWeighted2D`. -/
private theorem sum_abs_le_of_orbitBound {X : ℕ} (hX : 16 ≤ X) {k : ℤ} {C : ℝ}
    (hC : 0 ≤ C)
    (hOrb : (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k) ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5)
    {f : ℕ → ℝ}
    (hf : ∀ ℓ ∈ levelRangeTwo X,
      (f ℓ) ^ 2 ≤ (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k) :
    (∑ ℓ ∈ levelRangeTwo X, |f ℓ|) ≤
      Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hbase := sum_abs_le_sqrt_card_mul_sqrt_sum_of_sq_le (levelRangeTwo X) hf
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsqrtXpos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
  have hcard : ((levelRangeTwo X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have hlr : levelRangeTwo X = levelRange169 X := rfl
    rw [hlr]
    exact card_levelRange169_le X hX
  have hsumw_nn : 0 ≤ ∑ ℓ ∈ levelRangeTwo X,
      (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
    apply Finset.sum_nonneg
    intro ℓ _
    apply mul_nonneg (by positivity)
    exact orbitWeighted2D_nonneg _ _ _ _ _
  have hL : (0 : ℝ) < Real.log (X : ℝ) := hlogpos
  have hstep : Real.sqrt ((levelRangeTwo X).card : ℝ) *
      Real.sqrt (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k) ≤
      Real.sqrt (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
        Real.sqrt (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) := by
    have h1 : Real.sqrt ((levelRangeTwo X).card : ℝ) ≤
        Real.sqrt (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) :=
      Real.sqrt_le_sqrt hcard
    have h2 : Real.sqrt (∑ ℓ ∈ levelRangeTwo X,
        (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k) ≤
        Real.sqrt (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) :=
      Real.sqrt_le_sqrt hOrb
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine le_trans hbase (le_trans hstep ?_)
  -- Evaluate the product of square roots.
  have ha_nn : 0 ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by positivity
  have hprod : Real.sqrt (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
      Real.sqrt (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) =
      Real.sqrt ((Real.sqrt (2 * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2) := by
    rw [← Real.sqrt_mul ha_nn]
    congr 1
    have hsqrtX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hXpos)
    have hsqC : Real.sqrt (C * 2) ^ 2 = C * 2 := Real.sq_sqrt (by positivity)
    have hLne : Real.log (X : ℝ) ≠ 0 := hL.ne'
    field_simp
    ring_nf
    rw [hsqC, sq, hsqrtX]
    ring
  rw [hprod, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

/-! ## 8. Scalar AP discrepancy controls the three Chebotarev centres -/

/-- **The scalar AP sum under `HrAll`** controls all three AP centre gaps. -/
theorem APCentreSum_of_APLevelDevTwo {k : ℤ} (hHr : HrAll k)
    (hAP : APLevelDevTwo k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRangeTwo X,
        (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
         |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
         |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, X₀, hAPbound⟩ := hAP
  refine ⟨3 * C₀, by linarith, X₀, fun X hX => ?_⟩
  have hAPX := hAPbound X hX
  set πX : ℝ := (Nat.primeCounting X : ℝ) with hπdef
  -- Termwise bound by `3 * (1/ℓ) * |N − π/(ℓ−1)|`.
  have hterm : ∀ ℓ ∈ levelRangeTwo X,
      (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
            πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
         |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
         |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) ≤
        3 * ((1 / (ℓ : ℝ)) *
          |((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)|) := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
    have hℓ1ne : (ℓ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
      linarith
    have hcastℓ1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    have hdiag : Module.finrank ℚ (K2MN ℓ ℓ k) = ℓ ^ 2 * (ℓ - 1) :=
      finrank_K2MN_diag_of_hrAll hℓp h3 hHr
    have hleft : Module.finrank ℚ (K2MN ℓ 1 k) = ℓ * (ℓ - 1) :=
      finrank_K2MN_axis_left_of_hrAll hℓp h3 hHr
    have hright : Module.finrank ℚ (K2MN 1 ℓ k) = ℓ * (ℓ - 1) :=
      finrank_K2MN_axis_right_of_hrAll hℓp h3 hHr
    -- The three gap identities.
    have hgap1 : |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
          πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| =
        (1 / (ℓ : ℝ) ^ 2) *
          |((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)| := by
      rw [hdiag]
      have hden1 : ((ℓ ^ 2 * (ℓ - 1) : ℕ) : ℝ) = (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, hcastℓ1]
      rw [hden1]
      have hπeq : πX / ((ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1)) =
          (1 / (ℓ : ℝ) ^ 2) * (πX / ((ℓ : ℝ) - 1)) := by
        field_simp
      rw [hπeq]
      have hfac : ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
          (1 / (ℓ : ℝ) ^ 2) * (πX / ((ℓ : ℝ) - 1)) =
          (1 / (ℓ : ℝ) ^ 2) * (((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)) := by
        field_simp
      rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (ℓ : ℝ) ^ 2)]
    have hgap2 : |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
          πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| =
        (1 / (ℓ : ℝ)) *
          |((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)| := by
      rw [hleft]
      have hden2 : ((ℓ * (ℓ - 1) : ℕ) : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        rw [Nat.cast_mul, hcastℓ1]
      rw [hden2]
      have hπeq : πX / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) =
          (1 / (ℓ : ℝ)) * (πX / ((ℓ : ℝ) - 1)) := by
        field_simp
      rw [hπeq]
      have hfac : ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
          (1 / (ℓ : ℝ)) * (πX / ((ℓ : ℝ) - 1)) =
          (1 / (ℓ : ℝ)) * (((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)) := by
        field_simp
      rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (ℓ : ℝ))]
    have hgap3 : |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
          πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| =
        (1 / (ℓ : ℝ)) *
          |((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)| := by
      rw [hright]
      have hden2 : ((ℓ * (ℓ - 1) : ℕ) : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        rw [Nat.cast_mul, hcastℓ1]
      rw [hden2]
      have hπeq : πX / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) =
          (1 / (ℓ : ℝ)) * (πX / ((ℓ : ℝ) - 1)) := by
        field_simp
      rw [hπeq]
      have hfac : ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
          (1 / (ℓ : ℝ)) * (πX / ((ℓ : ℝ) - 1)) =
          (1 / (ℓ : ℝ)) * (((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)) := by
        field_simp
      rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (ℓ : ℝ))]
    rw [hgap1, hgap2, hgap3]
    have hle2 : (0 : ℝ) ≤ 1 / (ℓ : ℝ) ^ 2 := by positivity
    have hle1 : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
    have hℓge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    have h2le3 : (1 / (ℓ : ℝ) ^ 2) * |((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)| ≤
        (1 / (ℓ : ℝ)) * |((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)| := by
      have hsq : (1 : ℝ) / (ℓ : ℝ) ^ 2 ≤ 1 / (ℓ : ℝ) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (ℓ : ℝ) ^ 2)
          (by positivity : (0 : ℝ) < (ℓ : ℝ))]
        nlinarith
      exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
    nlinarith [abs_nonneg (((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1))]
  calc (∑ ℓ ∈ levelRangeTwo X,
        (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
              πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
           |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
              πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
           |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
              πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|))
      ≤ ∑ ℓ ∈ levelRangeTwo X,
          (3 * ((1 / (ℓ : ℝ)) *
            |((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)|)) :=
        Finset.sum_le_sum hterm
    _ = 3 * (∑ ℓ ∈ levelRangeTwo X,
          (1 / (ℓ : ℝ)) *
            |((apFinsetTwo X ℓ k).card : ℝ) - πX / ((ℓ : ℝ) - 1)|) := by
        rw [Finset.mul_sum]
    _ ≤ 3 * (C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
        exact hAPX
    _ = (3 * C₀) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-! ## 9. Main theorem: combined bound and full Kummer remainder -/

/-- Combined bound for the diagonal deviation together with the two axis
deviations against their Chebotarev centres. -/
private theorem combined_bound_of_weightedOrbit_apLevel {k : ℤ}
    (hHr : HrAll k) (hOrb : OrbitTwoLogFiveWeighted k) (hAP : APLevelDevTwo k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRangeTwo X,
        (kummerSignedDevTwo k X ℓ
          + |(levelCountTwo k X ℓ 1 : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|
          + |(levelCountTwo k X 1 ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_orb, hC_orb, X_orb, hOrbb⟩ := hOrb
  obtain ⟨C_ap, hC_ap, X_ap, hAPb⟩ := APCentreSum_of_APLevelDevTwo hHr hAP
  refine ⟨3 * Real.sqrt (2 * C_orb) + C_ap,
    by have : 0 < Real.sqrt (2 * C_orb) := Real.sqrt_pos.mpr (by linarith); linarith,
    max (max X_orb X_ap) 16, fun X hX => ?_⟩
  have hXorb : X_orb ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXap : X_ap ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set R : ℝ := Real.sqrt (2 * C_orb) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 with hRdef
  set N : ℕ → ℝ := fun ℓ => ((apFinsetTwo X ℓ k).card : ℝ) with hNdef
  set πX : ℝ := (Nat.primeCounting X : ℝ) with hπdef
  set fD : ℕ → ℝ := fun ℓ => (levelCountTwo k X ℓ ℓ : ℝ) - N ℓ / (ℓ : ℝ) ^ 2
    with hfDdef
  set fL : ℕ → ℝ := fun ℓ => (levelCountTwo k X ℓ 1 : ℝ) - N ℓ / (ℓ : ℝ)
    with hfLdef
  set fR : ℕ → ℝ := fun ℓ => (levelCountTwo k X 1 ℓ : ℝ) - N ℓ / (ℓ : ℝ)
    with hfRdef
  -- The three orbit-dominated sequences.
  have hfD : ∀ ℓ ∈ levelRangeTwo X,
      (fD ℓ) ^ 2 ≤ (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    have hsq := sq_levelDevTwo_le_orbitWeighted2D_240 (X := X) (k := k) hℓp h3
    have hnn := orbitWeighted2D_nonneg powResidueValTwo powResidueValTwo X ℓ k
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    calc (fD ℓ) ^ 2 = ((levelCountTwo k X ℓ ℓ : ℝ) - N ℓ / (ℓ : ℝ) ^ 2) ^ 2 := rfl
      _ ≤ orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := hsq
      _ = 1 * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := (one_mul _).symm
      _ ≤ (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k :=
          mul_le_mul_of_nonneg_right hℓ1 hnn
  have hfL : ∀ ℓ ∈ levelRangeTwo X,
      (fL ℓ) ^ 2 ≤ (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    exact sq_axisDev2D_left_le_ell_mul_orbitWeighted2D (X := X) (k := k) hℓp h3
  have hfR : ∀ ℓ ∈ levelRangeTwo X,
      (fR ℓ) ^ 2 ≤ (ℓ : ℝ) * orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ k := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    exact sq_axisDev2D_right_le_ell_mul_orbitWeighted2D (X := X) (k := k) hℓp h3
  have hsumD : (∑ ℓ ∈ levelRangeTwo X, |fD ℓ|) ≤ R :=
    sum_abs_le_of_orbitBound hX16 (le_of_lt (by linarith : 0 < C_orb)) (hOrbb X hXorb) hfD
  have hsumL : (∑ ℓ ∈ levelRangeTwo X, |fL ℓ|) ≤ R :=
    sum_abs_le_of_orbitBound hX16 (le_of_lt (by linarith : 0 < C_orb)) (hOrbb X hXorb) hfL
  have hsumR : (∑ ℓ ∈ levelRangeTwo X, |fR ℓ|) ≤ R :=
    sum_abs_le_of_orbitBound hX16 (le_of_lt (by linarith : 0 < C_orb)) (hOrbb X hXorb) hfR
  -- The AP-centre gap sum.
  have hAPX := hAPb X hXap
  have hgap : (∑ ℓ ∈ levelRangeTwo X,
      (|N ℓ / (ℓ : ℝ) ^ 2 -
          πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
       |N ℓ / (ℓ : ℝ) -
          πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
       |N ℓ / (ℓ : ℝ) -
          πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) ≤
      C_ap * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hAPX
  -- Pointwise triangle inequality.
  have hpt : ∀ ℓ ∈ levelRangeTwo X,
      (kummerSignedDevTwo k X ℓ
          + |(levelCountTwo k X ℓ 1 : ℝ) -
              πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|
          + |(levelCountTwo k X 1 ℓ : ℝ) -
              πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) ≤
        (|fD ℓ| + |fL ℓ| + |fR ℓ|) +
          (|N ℓ / (ℓ : ℝ) ^ 2 -
              πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
           |N ℓ / (ℓ : ℝ) -
              πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
           |N ℓ / (ℓ : ℝ) -
              πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) := by
    intro ℓ _
    have h1 : kummerSignedDevTwo k X ℓ ≤ |fD ℓ| +
        |N ℓ / (ℓ : ℝ) ^ 2 - πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| := by
      unfold kummerSignedDevTwo
      have htri := abs_sub_le ((levelCountTwo k X ℓ ℓ : ℝ)) (N ℓ / (ℓ : ℝ) ^ 2)
        (πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ))
      calc |(levelCountTwo k X ℓ ℓ : ℝ) -
            πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)|
          ≤ |(levelCountTwo k X ℓ ℓ : ℝ) - N ℓ / (ℓ : ℝ) ^ 2| +
              |N ℓ / (ℓ : ℝ) ^ 2 -
                πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| := htri
        _ = |fD ℓ| +
              |N ℓ / (ℓ : ℝ) ^ 2 -
                πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| := rfl
    have h2 : |(levelCountTwo k X ℓ 1 : ℝ) -
          πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| ≤ |fL ℓ| +
        |N ℓ / (ℓ : ℝ) - πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| := by
      have htri := abs_sub_le ((levelCountTwo k X ℓ 1 : ℝ)) (N ℓ / (ℓ : ℝ))
        (πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ))
      calc |(levelCountTwo k X ℓ 1 : ℝ) -
            πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|
          ≤ |(levelCountTwo k X ℓ 1 : ℝ) - N ℓ / (ℓ : ℝ)| +
              |N ℓ / (ℓ : ℝ) - πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| := htri
        _ = |fL ℓ| +
              |N ℓ / (ℓ : ℝ) - πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| := rfl
    have h3 : |(levelCountTwo k X 1 ℓ : ℝ) -
          πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| ≤ |fR ℓ| +
        |N ℓ / (ℓ : ℝ) - πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| := by
      have htri := abs_sub_le ((levelCountTwo k X 1 ℓ : ℝ)) (N ℓ / (ℓ : ℝ))
        (πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ))
      calc |(levelCountTwo k X 1 ℓ : ℝ) -
            πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|
          ≤ |(levelCountTwo k X 1 ℓ : ℝ) - N ℓ / (ℓ : ℝ)| +
              |N ℓ / (ℓ : ℝ) - πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| := htri
        _ = |fR ℓ| +
              |N ℓ / (ℓ : ℝ) - πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| := rfl
    linarith
  -- Sum the pointwise inequality and bound the two parts.
  have hsum_pt := Finset.sum_le_sum hpt
  have hsplit : (∑ ℓ ∈ levelRangeTwo X,
        ((|fD ℓ| + |fL ℓ| + |fR ℓ|) +
          (|N ℓ / (ℓ : ℝ) ^ 2 -
              πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
           |N ℓ / (ℓ : ℝ) -
              πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
           |N ℓ / (ℓ : ℝ) -
              πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|))) =
      ((∑ ℓ ∈ levelRangeTwo X, |fD ℓ|) + (∑ ℓ ∈ levelRangeTwo X, |fL ℓ|) +
        (∑ ℓ ∈ levelRangeTwo X, |fR ℓ|)) +
      (∑ ℓ ∈ levelRangeTwo X,
        (|N ℓ / (ℓ : ℝ) ^ 2 -
            πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
         |N ℓ / (ℓ : ℝ) -
            πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
         |N ℓ / (ℓ : ℝ) -
            πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine le_trans hsum_pt (le_trans (le_of_eq hsplit) ?_)
  have hRnn : 0 ≤ R := by positivity
  calc ((∑ ℓ ∈ levelRangeTwo X, |fD ℓ|) + (∑ ℓ ∈ levelRangeTwo X, |fL ℓ|) +
        (∑ ℓ ∈ levelRangeTwo X, |fR ℓ|)) +
      (∑ ℓ ∈ levelRangeTwo X,
        (|N ℓ / (ℓ : ℝ) ^ 2 -
            πX / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| +
         |N ℓ / (ℓ : ℝ) -
            πX / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
         |N ℓ / (ℓ : ℝ) -
            πX / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|))
      ≤ (R + R + R) + C_ap * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        apply add_le_add
        · linarith [hsumD, hsumL, hsumR]
        · exact hgap
    _ = (3 * Real.sqrt (2 * C_orb) + C_ap) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        rw [hRdef]
        ring

/-- **Main theorem**: `HrAll ∧ weighted 2-D orbit ∧ scalar AP ⟹
FullKummerRemainderTwo`.  No split primes, no exceptions, no 1-D orbit
statistics. -/
theorem FullKummerRemainderTwo_of_weightedOrbit_apLevel {k : ℤ}
    (hHr : HrAll k) (hOrb : OrbitTwoLogFiveWeighted k) (hAP : APLevelDevTwo k) :
    FullKummerRemainderTwo k := by
  obtain ⟨C, hC, X₀, hbound⟩ :=
    combined_bound_of_weightedOrbit_apLevel hHr hOrb hAP
  have hdiag : KummerSignedRemainderTwo k := by
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    refine le_trans (Finset.sum_le_sum (fun ℓ hℓ => ?_)) (hbound X hX)
    have hnn1 : 0 ≤ |(levelCountTwo k X ℓ 1 : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| := abs_nonneg _
    have hnn2 : 0 ≤ |(levelCountTwo k X 1 ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| := abs_nonneg _
    linarith
  have haxis : AxisRemainderTwo k := by
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    refine le_trans (Finset.sum_le_sum (fun ℓ hℓ => ?_)) (hbound X hX)
    have hnn : 0 ≤ kummerSignedDevTwo k X ℓ := by
      unfold kummerSignedDevTwo
      exact abs_nonneg _
    linarith
  exact ⟨hdiag, haxis⟩

end ProofGen.Erdos479
