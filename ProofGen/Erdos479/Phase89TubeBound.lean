module

public import ProofGen.Erdos479.Phase88LatticeCount
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Erdős Problem 479: Phase 89 — frontier-tube bound for `normLeOne`

Ingredient 2 toward `IdealCountingHyp K (1 - (finrank ℚ K)⁻¹)`: for the
norm-≤1 region `normLeOne K = fundamentalCone K ∩ {x | norm x ≤ 1}` in the
mixed space, and any fixed bounded set `B` (in Phase 90 assembly,
`B = F₀ - F₀` for a fundamental domain `F₀`, or a union of such over ideal
classes), the frontier tube at scale `t ≥ 1` satisfies

  `volume.real (frontier (t • normLeOne K) + B) ≤ C * t^(d - 1)`,

where `d = finrank ℚ K` and `volume` is the Haar volume on `mixedSpace K`.

Structure (checkpointed):

* **Scaling reduction (unconditional).** `frontier (t • S) = t • frontier S`
  for `t ≠ 0`; Haar scaling `μ.real (t • X) = t^(finrank ℝ E) * μ.real X`
  for `t ≥ 0`; set algebra `t • S + B = t • (S + t⁻¹ • B)`.  Hence the
  `t`-form bound for every `t ≥ 1` follows from the one-scale bound
  `μ.real (frontier S + ε • B) ≤ C₀ * ε` for `ε ∈ (0, 1]`, with the same
  constant `C₀`.

* **One-scale tube.** The frontier of `normLeOne K` is covered, after the
  norm-at-all-places map `Φ = normAtAllPlaces : mixedSpace K → realSpace K`,
  by finitely many definable pieces: the norm-1 slice
  `Σ = expMapBasis '' {w₀ = 0, others ∈ [0,1]}` and the cone-wall faces
  `F_{i,c} = expMapBasis '' {y ∈ closure (paramSet K) | y i = c}` for
  `i ≠ w₀`, `c ∈ {0, 1}`, plus the apex `0`.  Each piece is the image of a
  box-face under a Lipschitz parametrization (with the cone faces written
  in the radial coordinate `s = e^{y_{w₀}} ∈ [0,1]`), so its
  `δ`-neighbourhood in `realSpace K` has volume `O(δ)` by an explicit grid
  covering argument.  The mixed-space tube is enclosed in
  `Φ ⁻¹' (Φ '' frontier (normLeOne K) + ball δ)`, whose volume is computed
  by Mathlib's polar formula
  (`volume_eq_two_pow_mul_two_pi_pow_mul_integral`) with bounded weight
  `∏_{complex} x_w`.

The one-scale statement is packaged as the named proposition
`NormLeOneFrontierTubeHyp K B`, and is proved here for every bounded `B`
(`normLeOneFrontierTubeHyp_of_isBounded`).  The headline
`normLeOne_frontier_tube_bound` is therefore unconditional: for every
bounded `B` there is `C ≥ 0` with
`volume.real (frontier (t • normLeOne K) + B) ≤ C * t^(d-1)` for all
`t ≥ 1`.  (Intermediate conditional form:
`exists_measureReal_frontier_smul_normLeOne_add_le_of_hyp`.)
-/

@[expose] public section

namespace ProofGen.Erdos479.Phase89

open MeasureTheory Set
open scoped Pointwise Topology NNReal ENNReal

noncomputable section

/-! ## 1. Scaling reduction (unconditional, generic) -/

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S B : Set E}

/-- Frontier commutes with dilation by `t ≠ 0` (via `closure_smul₀'` and
`interior_smul₀`). -/
theorem frontier_smul_set {t : ℝ} (ht : t ≠ 0) (S : Set E) :
    frontier (t • S) = t • frontier S := by
  rw [frontier, frontier, closure_smul₀' ht, interior_smul₀ ht]
  ext y
  constructor
  · intro hy
    obtain ⟨hcl, hint⟩ := hy
    obtain ⟨x, hx, rfl⟩ := hcl
    exact ⟨x, ⟨hx, fun hmem => hint ⟨x, hmem, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hint⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    intro hmem
    obtain ⟨z, hz, hzz⟩ := hmem
    have hzx : z = x := by
      have h := congrArg (fun w => t⁻¹ • w) hzz
      simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using h
    exact hint (hzx ▸ hz)

/-- Set algebra: `t • S + B = t • (S + t⁻¹ • B)` for `t ≠ 0`. -/
theorem smul_add_eq_smul_add_inv_smul {t : ℝ} (ht : t ≠ 0) :
    t • S + B = t • (S + t⁻¹ • B) := by
  ext y
  constructor
  · intro hy
    obtain ⟨w, hw, b, hb, rfl⟩ := Set.mem_add.mp hy
    obtain ⟨x, hx, rfl⟩ := hw
    refine ⟨x + t⁻¹ • b, Set.mem_add.mpr ⟨x, hx, t⁻¹ • b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
    show t • (x + t⁻¹ • b) = t • x + b
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]
  · intro hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨x, hx, c, hc, rfl⟩ := Set.mem_add.mp hz
    obtain ⟨b, hb, rfl⟩ := hc
    refine Set.mem_add.mpr ⟨t • x, ⟨x, hx, rfl⟩, b, hb, ?_⟩
    show t • x + b = t • (x + t⁻¹ • b)
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [Measure.IsAddHaarMeasure μ]

/-- Haar scaling of `μ.real` under dilation by `t ≥ 0`. -/
theorem measureReal_smul_set {t : ℝ} (ht : 0 ≤ t) (X : Set E) :
    μ.real (t • X) = t ^ (Module.finrank ℝ E) * μ.real X := by
  rw [measureReal_def, measureReal_def, MeasureTheory.Measure.addHaar_smul_of_nonneg μ ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht _)]

/-- **Scaling reduction.** The one-scale bound
`μ.real (frontier S + ε • B) ≤ C₀ * ε` for `ε ∈ (0, 1]` implies the
`t`-form bound `μ.real (frontier (t • S) + B) ≤ C₀ * t^(d-1)` for `t ≥ 1`,
where `d = finrank ℝ E ≥ 1`. -/
theorem measureReal_frontier_smul_add_le_of_one_scale
    (hd : 0 < Module.finrank ℝ E) {C₀ : ℝ}
    (hone : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, μ.real (frontier S + ε • B) ≤ C₀ * ε)
    {t : ℝ} (ht : 1 ≤ t) :
    μ.real (frontier (t • S) + B) ≤ C₀ * t ^ (Module.finrank ℝ E - 1) := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have htne : t ≠ 0 := htpos.ne'
  have hpow : t ^ Module.finrank ℝ E * t⁻¹ = t ^ (Module.finrank ℝ E - 1) := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hd]
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ htne, mul_one, Nat.pred_eq_sub_one]
  have hinv : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
  calc μ.real (frontier (t • S) + B)
      = μ.real (t • (frontier S + t⁻¹ • B)) := by
        rw [frontier_smul_set htne, smul_add_eq_smul_add_inv_smul htne]
    _ = t ^ Module.finrank ℝ E * μ.real (frontier S + t⁻¹ • B) :=
        measureReal_smul_set htpos.le _
    _ ≤ t ^ Module.finrank ℝ E * (C₀ * t⁻¹) :=
        mul_le_mul_of_nonneg_left (hone t⁻¹ hinv) (pow_nonneg htpos.le _)
    _ = C₀ * t ^ (Module.finrank ℝ E - 1) := by
        rw [← hpow]; ring

end Scaling

/-! ## 2. Specialization to `normLeOne K` -/

section NormLeOneScaling

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone

variable {K : Type*} [Field K] [NumberField K] {B : Set (mixedSpace K)}

/-- `t • normLeOne K = fundamentalCone K ∩ {norm ≤ t^d}` for `t > 0`
(via `norm_smul` and `fundamentalCone.smul_mem_iff_mem`). -/
theorem smul_normLeOne {t : ℝ} (ht : 0 < t) :
    t • normLeOne K
      = fundamentalCone K ∩ {x | mixedEmbedding.norm x ≤ t ^ (Module.finrank ℚ K)} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_normLeOne] at hy
    refine ⟨(fundamentalCone.smul_mem_iff_mem ht.ne').mpr hy.1, ?_⟩
    rw [Set.mem_ofPred_eq, mixedEmbedding.norm_smul, abs_of_pos ht]
    calc t ^ Module.finrank ℚ K * mixedEmbedding.norm y
        ≤ t ^ Module.finrank ℚ K * 1 :=
          mul_le_mul_of_nonneg_left hy.2 (pow_nonneg ht.le _)
      _ = t ^ Module.finrank ℚ K := mul_one _
  · rintro ⟨hxcone, hxnorm⟩
    rw [Set.mem_ofPred_eq] at hxnorm
    refine ⟨t⁻¹ • x,
      mem_normLeOne.mpr ⟨(fundamentalCone.smul_mem_iff_mem (inv_ne_zero ht.ne')).mpr hxcone, ?_⟩,
      by show t • (t⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht)]
    calc (t⁻¹) ^ Module.finrank ℚ K * mixedEmbedding.norm x
        ≤ (t⁻¹) ^ Module.finrank ℚ K * t ^ Module.finrank ℚ K :=
          mul_le_mul_of_nonneg_left hxnorm (pow_nonneg (inv_pos.mpr ht).le _)
      _ = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]

open scoped Classical in
/-- **One-scale tube hypothesis.** For a fixed set `B` (in the
application, a bounded fundamental-domain difference `F₀ - F₀`):
there is `C₀ ≥ 0` with `μ.real (frontier (normLeOne K) + ε • B) ≤ C₀ * ε`
for all `ε ∈ (0, 1]`, `μ = volume` on `mixedSpace K`. -/
def NormLeOneFrontierTubeHyp (K : Type*) [Field K] [NumberField K]
    (B : Set (mixedSpace K)) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
    volume.real (frontier (normLeOne K) + ε • B) ≤ C₀ * ε

open scoped Classical in
/-- **Conditional `t`-form tube bound.** The one-scale hypothesis
`NormLeOneFrontierTubeHyp K B` implies
`volume.real (frontier (t • normLeOne K) + B) ≤ C * t^(d-1)` for all
`t ≥ 1`, with `d = finrank ℚ K` and the same constant.  This is
unconditional scaling (§1) specialized via
`finrank ℝ (mixedSpace K) = finrank ℚ K`. -/
theorem exists_measureReal_frontier_smul_normLeOne_add_le_of_hyp
    (h : NormLeOneFrontierTubeHyp K B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ici (1 : ℝ),
      volume.real (frontier (t • normLeOne K) + B)
        ≤ C * t ^ (Module.finrank ℚ K - 1) := by
  obtain ⟨C₀, hC₀, hone⟩ := h
  refine ⟨C₀, hC₀, fun t ht => ?_⟩
  have h' := measureReal_frontier_smul_add_le_of_one_scale
    (μ := volume) (S := normLeOne K) (B := B)
    (C₀ := C₀) (by rw [mixedEmbedding.finrank]; exact Module.finrank_pos) hone ht
  rwa [mixedEmbedding.finrank] at h'

end NormLeOneScaling

/-! ## 3. Lipschitz bound on compact convex sets, and the grid-cover tube lemma -/

section LipschitzHelper

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}

/-- A `C¹` map is Lipschitz on any compact convex set: the derivative norm
attains a bound on the set, then Mathlib's mean-value estimate
(`Convex.lipschitzOnWith_of_nnNorm_fderiv_le`) applies. -/
theorem exists_lipschitzOnWith_of_contDiff (hf : ContDiff ℝ 1 f) {s : Set E}
    (hs : Convex ℝ s) (hsc : IsCompact s) : ∃ L : ℝ≥0, LipschitzOnWith L f s := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · exact ⟨0, lipschitzOnWith_empty 0 f⟩
  · obtain ⟨x, hxs, hmax⟩ := hsc.exists_isMaxOn hsne
      ((hf.continuous_fderiv one_ne_zero).nnNorm.continuousOn)
    exact ⟨‖fderiv ℝ f x‖₊, hs.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y _ => (hf.differentiable one_ne_zero) y) (fun y hy => hmax hy)⟩

end LipschitzHelper

section BoxFace

variable {ι : Type*} [DecidableEq ι]

/-- The box-face in `ι → ℝ` with coordinate `i₀` fixed to `c` and all other
coordinates in `[0, 1]`.  These are the source domains of the frontier-piece
parametrizations in `realSpace K`. -/
def boxFace (i₀ : ι) (c : ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun w => if w = i₀ then {c} else Set.Icc 0 1

theorem mem_boxFace {i₀ : ι} {c : ℝ} {y : ι → ℝ} :
    y ∈ boxFace i₀ c ↔ y i₀ = c ∧ ∀ w, w ≠ i₀ → y w ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    rw [boxFace, Set.mem_univ_pi] at h
    exact ⟨Set.mem_singleton_iff.mp (by simpa using h i₀),
      fun w hw => by simpa [hw] using h w⟩
  · rintro ⟨h1, h2⟩
    rw [boxFace, Set.mem_univ_pi]
    intro w
    by_cases hw : w = i₀
    · subst hw; simpa using h1
    · simp [hw, h2 w hw]

theorem convex_boxFace (i₀ : ι) (c : ℝ) : Convex ℝ (boxFace i₀ c) := by
  rw [boxFace]
  exact convex_pi fun w _ => by
    split_ifs
    · exact convex_singleton _
    · exact convex_Icc 0 1

theorem isCompact_boxFace (i₀ : ι) (c : ℝ) : IsCompact (boxFace i₀ c) := by
  rw [boxFace]
  exact isCompact_univ_pi fun w => by
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_Icc

variable [Fintype ι] [Nonempty ι]

/-- **Grid-cover tube lemma.** If `Ψ` is Lipschitz on a box-face (one
coordinate fixed, the rest in `[0,1]`) in `ι → ℝ`, then the volume of
`Ψ '' boxFace + ball δ` is `O(δ)`: cover the face by a grid of mesh
`η = δ / (L+1)` (at most `(2/η)^(card ι - 1)` centres), map to balls of
radius `2δ` (volume `(4δ)^(card ι)` each). -/
theorem volume_boxFace_image_add_closedBall_le {Ψ : (ι → ℝ) → (ι → ℝ)} {i₀ : ι} {c : ℝ}
    {L : ℝ≥0} (hLip : LipschitzOnWith L Ψ (boxFace i₀ c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      volume ((Ψ '' boxFace i₀ c) + Metric.closedBall 0 δ) ≤ ENNReal.ofReal (C * δ) := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
    ⟨Fintype.card ι - 1, (Nat.sub_add_cancel hcard).symm⟩
  refine ⟨(8 * ((L : ℝ) + 1)) ^ m * 4, by positivity, fun δ hδ => ?_⟩
  obtain ⟨hδpos, hδ1⟩ := hδ
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hL1' : (1 : ℝ) ≤ (L : ℝ) + 1 := le_add_of_nonneg_left L.2
  set η := δ / ((L : ℝ) + 1) with hηdef
  have hηpos : 0 < η := div_pos hδpos hL1
  have hηδ : η ≤ δ := by
    rw [hηdef, div_eq_mul_inv]
    calc δ * ((L : ℝ) + 1)⁻¹ ≤ δ * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hL1') hδpos.le
      _ = δ := mul_one _
  have hη1 : η ≤ 1 := le_trans hηδ hδ1
  -- grid finsets per coordinate
  set Gw : ι → Finset ℝ := fun w =>
    if w = i₀ then {c} else (Finset.range (⌊η⁻¹⌋₊ + 1)).image (fun k : ℕ => (k : ℝ) * η) with hGw
  set G : Finset (ι → ℝ) := Fintype.piFinset Gw with hG
  have hcover : ∀ y ∈ boxFace i₀ c, ∃ g ∈ G, dist y g ≤ η ∧ g ∈ boxFace i₀ c := by
    intro y hy
    obtain ⟨hyi, hy01⟩ := mem_boxFace.mp hy
    have hkle : ∀ w, w ≠ i₀ →
        (⌊y w / η⌋₊ : ℝ) * η ≤ y w ∧ y w < ((⌊y w / η⌋₊ : ℝ) + 1) * η := by
      intro w hw
      have hwy := hy01 w hw
      constructor
      · exact (le_div_iff₀ hηpos).mp (Nat.floor_le (div_nonneg hwy.1 hηpos.le))
      · have h := Nat.lt_floor_add_one (y w / η)
        exact (div_lt_iff₀ hηpos).mp h
    refine ⟨fun w => if w = i₀ then c else (⌊y w / η⌋₊ : ℝ) * η, ?_, ?_, ?_⟩
    · rw [hG, Fintype.mem_piFinset]
      intro w
      by_cases hw : w = i₀
      · subst hw; simp [hGw]
      · have hwy := hy01 w hw
        have hlt : ⌊y w / η⌋₊ < ⌊η⁻¹⌋₊ + 1 := by
          apply Nat.lt_succ_of_le
          apply Nat.floor_mono
          rw [div_le_iff₀ hηpos, inv_mul_cancel₀ hηpos.ne']
          exact hwy.2
        have hmem : (⌊y w / η⌋₊ : ℝ) * η ∈ Gw w := by
          simp only [hGw, ite_eq_right hw]
          exact Finset.mem_image.mpr ⟨⌊y w / η⌋₊, Finset.mem_range.mpr hlt, rfl⟩
        simpa [hw] using hmem
    · rw [dist_eq_norm, pi_norm_le_iff_of_nonempty]
      intro w
      by_cases hw : w = i₀
      · subst hw
        simp [Pi.sub_apply, hyi, hηpos.le]
      · have hdiff : (y - fun w => if w = i₀ then c else (⌊y w / η⌋₊ : ℝ) * η) w
            = y w - (⌊y w / η⌋₊ : ℝ) * η := by simp [Pi.sub_apply, hw]
        rw [hdiff, Real.norm_eq_abs]
        apply abs_le.mpr
        constructor <;> have hk := hkle w hw <;> linarith [hk.1, hk.2.le, hηpos.le]
    · rw [mem_boxFace]
      refine ⟨by simp, fun w hw => ?_⟩
      have hwy := hy01 w hw
      have hk := hkle w hw
      simp only [ite_eq_right hw]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hηpos.le, le_trans hk.1 hwy.2⟩
  have htube : (Ψ '' boxFace i₀ c) + Metric.closedBall 0 δ
      ⊆ ⋃ g ∈ G, Metric.closedBall (Ψ g) (2 * δ) := by
    rintro z ⟨p, hp, b, hb, rfl⟩
    obtain ⟨y, hyD, rfl⟩ := hp
    obtain ⟨g, hgG, hdist, hgD⟩ := hcover y hyD
    refine Set.mem_biUnion hgG ?_
    rw [Metric.mem_closedBall]
    have hb2 : ‖b‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
    have hLip' : dist (Ψ y) (Ψ g) ≤ δ := by
      calc dist (Ψ y) (Ψ g) ≤ (L : ℝ) * dist y g := hLip.dist_le_mul y hyD g hgD
        _ ≤ (L : ℝ) * η := mul_le_mul_of_nonneg_left hdist L.2
        _ ≤ δ := by
            rw [hηdef, ← mul_div_assoc, div_le_iff₀ hL1]
            have hL0 := L.2
            nlinarith [mul_nonneg hL0 hδpos.le]
    calc dist (Ψ y + b) (Ψ g)
        ≤ dist (Ψ y + b) (Ψ y) + dist (Ψ y) (Ψ g) := dist_triangle _ _ _
      _ ≤ δ + δ := add_le_add (by simpa [dist_eq_norm, add_sub_cancel_left] using hb2) hLip'
      _ = 2 * δ := by ring
  have hball : ∀ x : ι → ℝ, volume (Metric.closedBall x (2 * δ))
      ≤ ENNReal.ofReal ((4 * δ) ^ (Fintype.card ι)) := by
    intro x
    calc volume (Metric.closedBall x (2 * δ))
        ≤ volume (Set.univ.pi fun w => Set.Icc (x w - 2 * δ) (x w + 2 * δ)) := by
          apply measure_mono
          intro z hz
          rw [Set.mem_univ_pi]
          intro w
          rw [Metric.mem_closedBall] at hz
          have hw : dist (z w) (x w) ≤ 2 * δ := by
            calc dist (z w) (x w) = ‖(z - x) w‖ := by
                  simp [dist_eq_norm, Pi.sub_apply, Real.norm_eq_abs]
              _ ≤ ‖z - x‖ := norm_le_pi_norm _ _
              _ = dist z x := (dist_eq_norm z x).symm
              _ ≤ 2 * δ := hz
          rw [Real.dist_eq] at hw
          obtain ⟨h1, h2⟩ := abs_le.mp hw
          exact ⟨by linarith, by linarith⟩
      _ = ∏ w, volume (Set.Icc (x w - 2 * δ) (x w + 2 * δ)) := volume_pi_pi _
      _ = ∏ _w : ι, ENNReal.ofReal (4 * δ) := by
          congr with w
          rw [Real.volume_Icc]
          congr 1
          ring
      _ = ENNReal.ofReal ((4 * δ) ^ (Fintype.card ι)) := by
          rw [Finset.prod_const, Finset.card_univ,
            ENNReal.ofReal_pow (mul_nonneg (by norm_num) hδpos.le)]
  have hcardG : (G.card : ℝ) ≤ (2 / η) ^ m := by
    have hprod : (G.card : ℝ)
        = ∏ w ∈ Finset.univ.erase i₀, ((Gw w).card : ℝ) := by
      rw [hG, Fintype.card_piFinset, Nat.cast_prod,
        ← Finset.mul_prod_erase Finset.univ (fun w => ((Gw w).card : ℝ)) (Finset.mem_univ i₀)]
      simp [hGw]
    rw [hprod]
    calc ∏ w ∈ Finset.univ.erase i₀, ((Gw w).card : ℝ)
        ≤ ∏ _w ∈ Finset.univ.erase i₀, (2 / η) := by
          apply Finset.prod_le_prod₀
          · intro w _; exact Nat.cast_nonneg _
          · intro w hw
            have hwne : w ≠ i₀ := (Finset.mem_erase.mp hw).1
            have hGw' : Gw w
                = (Finset.range (⌊η⁻¹⌋₊ + 1)).image (fun k : ℕ => (k : ℝ) * η) := by
              simp [hGw, hwne]
            have hcardw : (Gw w).card ≤ ⌊η⁻¹⌋₊ + 1 := by
              rw [hGw']
              exact Finset.card_image_le.trans_eq (Finset.card_range _)
            have h1η : (1 : ℝ) ≤ η⁻¹ := by
              calc (1 : ℝ) = η * η⁻¹ := (mul_inv_cancel₀ hηpos.ne').symm
                _ ≤ 1 * η⁻¹ :=
                    mul_le_mul_of_nonneg_right hη1 (inv_nonneg.mpr hηpos.le)
                _ = η⁻¹ := one_mul _
            calc ((Gw w).card : ℝ) ≤ ((⌊η⁻¹⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcardw
              _ ≤ η⁻¹ + 1 := by
                  push_cast
                  have hf := Nat.floor_le (inv_nonneg.mpr hηpos.le) (a := η⁻¹)
                  linarith
              _ ≤ 2 / η := by
                  rw [div_eq_mul_inv]
                  linarith [h1η]
      _ = (2 / η) ^ m := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, hm, Nat.add_sub_cancel]
  have hkey : (2 / η) ^ m * (4 * δ) ^ (Fintype.card ι)
      = ((8 * ((L : ℝ) + 1)) ^ m * 4) * δ := by
    have h3 : (2 / η) * (4 * δ) = 8 * ((L : ℝ) + 1) := by
      rw [hηdef]
      field_simp
      ring
    calc (2 / η) ^ m * (4 * δ) ^ (Fintype.card ι)
        = ((2 / η) * (4 * δ)) ^ m * (4 * δ) := by
          rw [hm, pow_succ, mul_pow (2 / η) (4 * δ) m]; ring
      _ = (8 * ((L : ℝ) + 1)) ^ m * (4 * δ) := by rw [h3]
      _ = ((8 * ((L : ℝ) + 1)) ^ m * 4) * δ := by ring
  calc volume ((Ψ '' boxFace i₀ c) + Metric.closedBall 0 δ)
      ≤ volume (⋃ g ∈ G, Metric.closedBall (Ψ g) (2 * δ)) := measure_mono htube
    _ ≤ ∑ g ∈ G, volume (Metric.closedBall (Ψ g) (2 * δ)) :=
        measure_biUnion_finset_le G _
    _ ≤ ∑ _g ∈ G, ENNReal.ofReal ((4 * δ) ^ (Fintype.card ι)) :=
        Finset.sum_le_sum fun g _ => hball _
    _ = (G.card : ENNReal) * ENNReal.ofReal ((4 * δ) ^ (Fintype.card ι)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((2 / η) ^ m) * ENNReal.ofReal ((4 * δ) ^ (Fintype.card ι)) := by
        have hcast : (G.card : ENNReal) = ENNReal.ofReal (G.card : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
        rw [hcast]
        gcongr
    _ = ENNReal.ofReal (((8 * ((L : ℝ) + 1)) ^ m * 4) * δ) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 / η) ^ m), hkey]

end BoxFace

/-! ## 4. The frontier pieces in `realSpace K` and their parametrizations

`Σ` is the norm-1 slice `expMapBasis '' boxFace w₀ 0`.  For `i ≠ w₀` and
`c ∈ {0, 1}`, the cone-wall face is parametrized by
`coneParam i y = (y w₀) • expMapBasis (update y w₀ 0)` on `boxFace i c`:
the `w₀`-coordinate of the domain is the radial scale `e^{y_{w₀}} ∈ [0,1]`
(where `y` is a source point in `closure (paramSet K)`), and the other
coordinates are the remaining source coordinates. -/

section Pieces

open scoped Classical

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem

variable {K : Type*} [Field K] [NumberField K]

/-- The norm-1 slice piece in `realSpace K`. -/
def normOneSlice : Set (realSpace K) := expMapBasis '' boxFace w₀ 0

/-- The cone-wall parametrization: radial scale in the `w₀`-coordinate
times the unit-scale slice point of the remaining coordinates. -/
def coneParam (_i : InfinitePlace K) : realSpace K → realSpace K :=
  fun y => (y w₀) • expMapBasis (Function.update y w₀ 0)

/-- The cone-wall face piece in `realSpace K` at `y i = c`. -/
def coneFace (i : InfinitePlace K) (c : ℝ) : Set (realSpace K) :=
  coneParam i '' (boxFace i c)

theorem contDiff_expMapBasis :
    ContDiff ℝ 1 (expMapBasis : realSpace K → realSpace K) := by
  have hcoe : (expMapBasis : realSpace K → realSpace K)
      = fun x w => Real.exp ((w.mult : ℝ)⁻¹ * ((completeBasis K).equivFunL.symm x) w) := by
    funext x w
    rw [expMapBasis_apply, expMap_apply]
    rfl
  rw [hcoe]
  apply contDiff_pi.mpr
  intro w
  exact Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_apply ℝ _ w).comp (completeBasis K).equivFunL.symm.contDiff))

theorem exists_lipschitzOnWith_expMapBasis :
    ∃ L : ℝ≥0, LipschitzOnWith L (expMapBasis : realSpace K → realSpace K) (boxFace w₀ 0) :=
  exists_lipschitzOnWith_of_contDiff contDiff_expMapBasis
    (convex_boxFace w₀ 0) (isCompact_boxFace w₀ 0)

theorem contDiff_expMapBasis_update_zero :
    ContDiff ℝ 1 (fun y : realSpace K => expMapBasis (Function.update y w₀ 0)) := by
  have hupd : ContDiff ℝ 1 (fun y : realSpace K => Function.update y w₀ 0) := by
    apply contDiff_pi.mpr
    intro w
    by_cases hw : w = w₀
    · subst hw
      simpa using (contDiff_const : ContDiff ℝ 1 fun _ : realSpace K => (0 : ℝ))
    · simpa only [Function.update_of_ne hw] using contDiff_apply ℝ _ w
  exact contDiff_expMapBasis.comp hupd

theorem exists_lipschitzOnWith_coneParam {i : InfinitePlace K} (hi : i ≠ w₀) (c : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (coneParam i) (boxFace i c) := by
  obtain ⟨Lg, hLg⟩ := exists_lipschitzOnWith_of_contDiff contDiff_expMapBasis_update_zero
    (convex_boxFace i c) (isCompact_boxFace i c)
  have hDne : (boxFace i c).Nonempty := by
    refine ⟨fun w => if w = i then c else 0, ?_⟩
    rw [mem_boxFace]
    exact ⟨by simp, fun w hw => by simp [hw]⟩
  obtain ⟨y0, hy0, hmax⟩ := (isCompact_boxFace i c).exists_isMaxOn hDne
    ((continuous_norm.comp
      (contDiff_expMapBasis_update_zero.differentiable one_ne_zero).continuous).continuousOn)
  refine ⟨⟨‖expMapBasis (Function.update y0 w₀ 0)‖ + (Lg : ℝ),
    add_nonneg (norm_nonneg _) Lg.2⟩, ?_⟩
  refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
  intro x hx y hy
  have hx' := hx
  have hy' := hy
  rw [mem_boxFace] at hx hy
  have hcoord : |x w₀ - y w₀| ≤ dist x y := by
    calc |x w₀ - y w₀| = ‖(x - y) w₀‖ := by simp [Pi.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ := norm_le_pi_norm _ _
      _ = dist x y := (dist_eq_norm x y).symm
  have hxw0 : |x w₀| ≤ 1 := by
    have h := hx.2 w₀ (Ne.symm hi)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hyw0 : |y w₀| ≤ 1 := by
    have h := hy.2 w₀ (Ne.symm hi)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hgdist : ‖expMapBasis (Function.update x w₀ 0)
      - expMapBasis (Function.update y w₀ 0)‖ ≤ (Lg : ℝ) * dist x y := by
    have h := hLg.dist_le_mul x hx' y hy'
    rwa [dist_eq_norm] at h
  show dist (coneParam i x) (coneParam i y)
      ≤ (‖expMapBasis (Function.update y0 w₀ 0)‖ + (Lg : ℝ)) * dist x y
  rw [dist_eq_norm]
  show ‖(x w₀) • expMapBasis (Function.update x w₀ 0)
      - (y w₀) • expMapBasis (Function.update y w₀ 0)‖ ≤ _
  calc ‖(x w₀) • expMapBasis (Function.update x w₀ 0)
        - (y w₀) • expMapBasis (Function.update y w₀ 0)‖
      = ‖((x w₀) - (y w₀)) • expMapBasis (Function.update x w₀ 0)
        + (y w₀) • (expMapBasis (Function.update x w₀ 0)
          - expMapBasis (Function.update y w₀ 0))‖ := by
        congr 1
        rw [sub_smul, smul_sub]
        abel
    _ ≤ ‖((x w₀) - (y w₀)) • expMapBasis (Function.update x w₀ 0)‖
        + ‖(y w₀) • (expMapBasis (Function.update x w₀ 0)
          - expMapBasis (Function.update y w₀ 0))‖ := norm_add_le _ _
    _ = |x w₀ - y w₀| * ‖expMapBasis (Function.update x w₀ 0)‖
        + |y w₀| * ‖expMapBasis (Function.update x w₀ 0)
          - expMapBasis (Function.update y w₀ 0)‖ := by
        rw [_root_.norm_smul, _root_.norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ dist x y * ‖expMapBasis (Function.update y0 w₀ 0)‖
        + 1 * ((Lg : ℝ) * dist x y) :=
        add_le_add
          (mul_le_mul hcoord (hmax hx') (norm_nonneg _) dist_nonneg)
          (mul_le_mul hyw0 hgdist (norm_nonneg _) zero_le_one)
    _ = (‖expMapBasis (Function.update y0 w₀ 0)‖ + (Lg : ℝ)) * dist x y := by ring

/-- **Frontier decomposition in `realSpace K`.** The image of
`frontier (normLeOne K)` under `normAtAllPlaces` is covered by the
norm-1 slice `Σ`, the cone-wall faces `coneFace i 0 ∪ coneFace i 1` for
`i ≠ w₀`, and the apex `{0}`: a frontier point maps to `expMapBasis y`
with `y ∈ closure (paramSet K)`; `y ∉ interior (paramSet K)` forces some
coordinate onto a box face (`y_{w₀} = 0`, or `y i ∈ {0, 1}`). -/
theorem normAtAllPlaces_image_frontier_subset :
    normAtAllPlaces '' frontier (normLeOne K)
      ⊆ normOneSlice ∪ (⋃ i ∈ Finset.univ.erase w₀, coneFace i 0 ∪ coneFace i 1) ∪ {0} := by
  rintro p ⟨x, hx, rfl⟩
  have hxcl : x ∈ closure (normLeOne K) := frontier_subset_closure hx
  have hxint : x ∉ interior (normLeOne K) := hx.2
  by_cases h0 : normAtAllPlaces x = 0
  · exact Or.inr h0
  · have hcpt : normAtAllPlaces x ∈ compactSet K := closure_normLeOne_subset K hxcl
    rw [compactSet_eq_union] at hcpt
    rcases hcpt with hcpt | hcpt
    · obtain ⟨y, hy, hyx⟩ := hcpt
      have hynint : y ∉ interior (paramSet K) := by
        intro hyint
        exact hxint (subset_interior_normLeOne K ⟨y, hyint, hyx⟩)
      have hy' : ∀ w, y w ∈ (if w = w₀ then Set.Iic 0 else Set.Icc 0 1) := by
        have h := hy
        rw [closure_paramSet, Set.mem_univ_pi] at h
        exact h
      have hex : ∃ w, y w ∉ (if w = w₀ then Set.Iio 0 else Set.Ioo 0 1) := by
        by_contra hcon
        push Not at hcon
        exact hynint (by rw [interior_paramSet, Set.mem_univ_pi]; exact hcon)
      obtain ⟨w, hwbad⟩ := hex
      by_cases hw0 : w = w₀
      · subst hw0
        have hyw0le : y w₀ ≤ 0 := by simpa using hy' w₀
        have hyw0ge : ¬ y w₀ < 0 := by simpa using hwbad
        have hybox : y ∈ boxFace w₀ 0 := by
          rw [mem_boxFace]
          refine ⟨le_antisymm hyw0le (le_of_not_gt hyw0ge), fun v hv => ?_⟩
          simpa [hv] using hy' v
        exact Or.inl (Or.inl ⟨y, hybox, hyx⟩)
      · have hywIcc : y w ∈ Set.Icc (0 : ℝ) 1 := by simpa [hw0] using hy' w
        have hbad' : y w ∉ Set.Ioo (0 : ℝ) 1 := by simpa [hw0] using hwbad
        have hyc : y w = 0 ∨ y w = 1 := by
          by_cases h : y w = 0
          · exact Or.inl h
          · refine Or.inr ?_
            have hpos : 0 < y w := lt_of_le_of_ne hywIcc.1 (Ne.symm h)
            by_contra hne1
            exact hbad' ⟨hpos, lt_of_le_of_ne hywIcc.2 hne1⟩
        have hyw0le : y w₀ ≤ 0 := by simpa using hy' w₀
        have himg : normAtAllPlaces x ∈ coneFace w (y w) := by
          refine ⟨Function.update y w₀ (Real.exp (y w₀)), ?_, ?_⟩
          · rw [mem_boxFace]
            refine ⟨by simp [Function.update, hw0], fun v hv => ?_⟩
            by_cases hv0 : v = w₀
            · subst hv0
              have h1 : Function.update y w₀ (Real.exp (y w₀)) w₀
                  = Real.exp (y w₀) := by simp [Function.update]
              rw [h1]
              exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr hyw0le⟩
            · have h1 : Function.update y w₀ (Real.exp (y w₀)) v = y v := by
                simp [Function.update, hv0]
              rw [h1]
              simpa [hv0] using hy' v
          · show coneParam w (Function.update y w₀ (Real.exp (y w₀)))
              = normAtAllPlaces x
            rw [← hyx]
            have hupd : Function.update (Function.update y w₀ (Real.exp (y w₀))) w₀ 0
                = Function.update y w₀ 0 := by
              funext v
              by_cases hv : v = w₀
              · subst hv; simp [Function.update]
              · simp [Function.update, hv]
            have hfun : Function.update y w₀ 0
                = (fun i => if i = w₀ then 0 else y i) := by
              funext v
              by_cases hv : v = w₀ <;> simp [Function.update, hv]
            show (Function.update y w₀ (Real.exp (y w₀))) w₀
                • expMapBasis (Function.update (Function.update y w₀ (Real.exp (y w₀))) w₀ 0)
                = expMapBasis y
            rw [hupd, hfun, expMapBasis_apply'' y]
            congr 1
            simp [Function.update]
        rcases hyc with hc | hc
        · have himg0 := himg
          rw [hc] at himg0
          exact Or.inl (Or.inr (Set.mem_biUnion
            (Finset.mem_erase.mpr ⟨hw0, Finset.mem_univ w⟩) (Or.inl himg0)))
        · have himg1 := himg
          rw [hc] at himg1
          exact Or.inl (Or.inr (Set.mem_biUnion
            (Finset.mem_erase.mpr ⟨hw0, Finset.mem_univ w⟩) (Or.inr himg1)))
    · exact Or.inr hcpt

/-- `normAtAllPlaces` is `1`-Lipschitz for the supremum norms: each
coordinate is a place-norm, controlled by `‖x - y‖` via
`norm_eq_sup'_normAtPlace`. -/
theorem dist_normAtAllPlaces_le {x y : mixedSpace K} :
    dist (normAtAllPlaces x) (normAtAllPlaces y) ≤ dist x y := by
  have hle : ∀ z : mixedSpace K, ∀ w, normAtPlace w z ≤ ‖z‖ := by
    intro z w
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun w => normAtPlace w z) (Finset.mem_univ w)
  have h1 : ∀ w, normAtPlace w x ≤ normAtPlace w y + ‖x - y‖ := by
    intro w
    have h := normAtPlace_add_le w (x - y) y
    rw [sub_add_cancel] at h
    linarith [hle (x - y) w]
  have h2 : ∀ w, normAtPlace w y ≤ normAtPlace w x + ‖x - y‖ := by
    intro w
    have h := normAtPlace_add_le w (y - x) x
    rw [sub_add_cancel] at h
    have hle' := hle (y - x) w
    rw [norm_sub_rev] at hle'
    linarith [h, hle']
  simp only [dist_eq_norm]
  rw [pi_norm_le_iff_of_nonempty]
  intro w
  simp only [Pi.sub_apply, normAtAllPlaces_apply, Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith [h1 w, h2 w]

/-- **Real-space tube bound.** The volume of the `δ`-neighbourhood
(`δ ∈ (0,1]`) of `normAtAllPlaces '' frontier (normLeOne K)` in
`realSpace K` is `O(δ)`: decompose into the norm-1 slice, the cone-wall
faces, and `{0}`; each piece is a Lipschitz image of a box-face. -/
theorem volume_normAtAllPlaces_image_frontier_add_closedBall_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      volume ((normAtAllPlaces '' frontier (normLeOne K)) + Metric.closedBall 0 δ)
        ≤ ENNReal.ofReal (C * δ) := by
  -- bound for the norm-1 slice
  obtain ⟨LS, hLS⟩ := exists_lipschitzOnWith_expMapBasis (K := K)
  obtain ⟨CS, hCS0, hSb⟩ := volume_boxFace_image_add_closedBall_le (Ψ := expMapBasis) hLS
  -- bound for the apex piece, via the constant parametrization
  have h0mem : (0 : realSpace K) ∈ boxFace w₀ 0 :=
    mem_boxFace.mpr ⟨rfl, fun w _ => ⟨le_refl 0, zero_le_one⟩⟩
  have hLip0 : LipschitzOnWith 0 (fun _ : realSpace K => (0 : realSpace K)) (boxFace w₀ 0) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ => by simp
  obtain ⟨C0, hC00, h0b⟩ :=
    volume_boxFace_image_add_closedBall_le (Ψ := fun _ : realSpace K => (0 : realSpace K)) hLip0
  have h0img : (fun _ : realSpace K => (0 : realSpace K)) '' boxFace w₀ 0 = {0} := by
    ext z
    constructor
    · rintro ⟨y, -, rfl⟩
      rfl
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨0, h0mem, rfl⟩
  rw [h0img] at h0b
  -- bounds for the cone faces, with constants chosen non-dependently
  have hface : ∀ i : InfinitePlace K, ∀ c : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, i ≠ w₀ → (c = 0 ∨ c = 1) →
        volume ((coneFace i c) + Metric.closedBall 0 δ) ≤ ENNReal.ofReal (C * δ) := by
    intro i c
    by_cases hi : i ≠ w₀
    · by_cases hc : c = 0 ∨ c = 1
      · obtain ⟨L, hL⟩ := exists_lipschitzOnWith_coneParam hi c
        obtain ⟨C, hC0, hb⟩ :=
          volume_boxFace_image_add_closedBall_le (Ψ := coneParam i) hL
        exact ⟨C, hC0, fun δ hδmem _ _ => hb δ hδmem⟩
      · exact ⟨0, le_refl 0, fun δ _ _ hc' => (hc hc').elim⟩
    · exact ⟨0, le_refl 0, fun δ _ hi' _ => (hi hi').elim⟩
  choose Cf hCf0 hCf using hface
  refine ⟨CS + (∑ i ∈ Finset.univ.erase w₀, (Cf i 0 + Cf i 1)) + C0,
    add_nonneg (add_nonneg hCS0 (Finset.sum_nonneg fun i _ =>
      add_nonneg (hCf0 i 0) (hCf0 i 1))) hC00, fun δ hδ => ?_⟩
  have hδmem : δ ∈ Set.Ioc (0 : ℝ) 1 := hδ
  obtain ⟨hδpos, hδ1⟩ := hδ
  have hsubset : (normAtAllPlaces '' frontier (normLeOne K)) + Metric.closedBall 0 δ
      ⊆ (normOneSlice + Metric.closedBall 0 δ)
        ∪ (⋃ i ∈ Finset.univ.erase w₀,
            (coneFace i 0 + Metric.closedBall 0 δ) ∪ (coneFace i 1 + Metric.closedBall 0 δ))
        ∪ Metric.closedBall 0 δ := by
    rintro z ⟨p, hp, b, hb, rfl⟩
    rcases normAtAllPlaces_image_frontier_subset hp with (hp | hp) | hp
    · exact Or.inl (Or.inl ⟨p, hp, b, hb, rfl⟩)
    · obtain ⟨i, his, hp'⟩ := Set.mem_iUnion₂.mp hp
      rcases hp' with hp' | hp'
      · exact Or.inl (Or.inr (Set.mem_biUnion his (Or.inl ⟨p, hp', b, hb, rfl⟩)))
      · exact Or.inl (Or.inr (Set.mem_biUnion his (Or.inr ⟨p, hp', b, hb, rfl⟩)))
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr (by simpa using hb)
  have hsum : (∑ i ∈ Finset.univ.erase w₀,
        (ENNReal.ofReal (Cf i 0 * δ) + ENNReal.ofReal (Cf i 1 * δ)))
      = ENNReal.ofReal (∑ i ∈ Finset.univ.erase w₀, (Cf i 0 * δ + Cf i 1 * δ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      add_nonneg (mul_nonneg (hCf0 i 0) hδpos.le) (mul_nonneg (hCf0 i 1) hδpos.le))]
    exact Finset.sum_congr rfl fun i _ =>
      (ENNReal.ofReal_add (mul_nonneg (hCf0 i 0) hδpos.le)
        (mul_nonneg (hCf0 i 1) hδpos.le)).symm
  have h0b' : volume (Metric.closedBall (0 : realSpace K) δ)
      ≤ ENNReal.ofReal (C0 * δ) := by
    have heq : ({0} : Set (realSpace K)) + Metric.closedBall 0 δ
        = Metric.closedBall 0 δ := by
      ext z
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [Set.mem_singleton_iff] at ha
        subst ha
        simpa using hb
      · intro hz
        exact ⟨0, rfl, z, hz, by simp⟩
    have h := h0b δ hδmem
    rwa [heq] at h
  calc volume ((normAtAllPlaces '' frontier (normLeOne K)) + Metric.closedBall 0 δ)
      ≤ volume ((normOneSlice + Metric.closedBall 0 δ)
          ∪ (⋃ i ∈ Finset.univ.erase w₀,
              (coneFace i 0 + Metric.closedBall 0 δ) ∪ (coneFace i 1 + Metric.closedBall 0 δ))
          ∪ Metric.closedBall 0 δ) := measure_mono hsubset
    _ ≤ volume (normOneSlice + Metric.closedBall 0 δ)
          + volume (⋃ i ∈ Finset.univ.erase w₀,
              (coneFace i 0 + Metric.closedBall 0 δ) ∪ (coneFace i 1 + Metric.closedBall 0 δ))
          + volume (Metric.closedBall 0 δ) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (CS * δ)
          + (∑ i ∈ Finset.univ.erase w₀,
              (ENNReal.ofReal (Cf i 0 * δ) + ENNReal.ofReal (Cf i 1 * δ)))
          + ENNReal.ofReal (C0 * δ) := by
        apply add_le_add _ h0b'
        apply add_le_add (hSb δ hδmem)
        refine (measure_biUnion_finset_le (Finset.univ.erase w₀) _).trans ?_
        apply Finset.sum_le_sum
        intro i his
        have hi : i ≠ w₀ := (Finset.mem_erase.mp his).1
        exact (measure_union_le _ _).trans (add_le_add
          (hCf i 0 δ hδmem hi (Or.inl rfl)) (hCf i 1 δ hδmem hi (Or.inr rfl)))
    _ = ENNReal.ofReal ((CS + (∑ i ∈ Finset.univ.erase w₀, (Cf i 0 + Cf i 1)) + C0) * δ) := by
        rw [hsum, ← ENNReal.ofReal_add (mul_nonneg hCS0 hδpos.le)
            (Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg (hCf0 i 0) hδpos.le)
              (mul_nonneg (hCf0 i 1) hδpos.le)),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hCS0 hδpos.le)
            (Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg (hCf0 i 0) hδpos.le)
              (mul_nonneg (hCf0 i 1) hδpos.le))) (mul_nonneg hC00 hδpos.le)]
        congr 1
        rw [add_mul, add_mul, Finset.sum_mul]
        congr 1
        congr 1
        exact Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm

/-- **One-scale tube bound (discharging `NormLeOneFrontierTubeHyp`).**
For every bounded `B ⊆ mixedSpace K` there is `C₀ ≥ 0` with
`volume.real (frontier (normLeOne K) + ε • B) ≤ C₀ * ε` for
`ε ∈ (0, 1]`.  Proof: enclose the tube in
`normAtAllPlaces ⁻¹' (normAtAllPlaces '' frontier (normLeOne K) + ball (εR))`
(`B ⊆ ball 0 R`, `normAtAllPlaces` is `1`-Lipschitz), compute its volume
by the polar formula with weight `∏_{complex} x_w` bounded by `U^(number
of complex places)` on the compact image, and bound the real-space tube
volume by the grid lemma (§D1), with a separate trivial bound when
`εR > 1`. -/
theorem normLeOneFrontierTubeHyp_of_isBounded {B : Set (mixedSpace K)}
    (hB : Bornology.IsBounded B) :
    NormLeOneFrontierTubeHyp K B := by
  obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : mixedSpace K)).mp hB
  set R := max R0 1 with hRdef
  have hR1 : (1 : ℝ) ≤ R := le_max_right _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hBR : B ⊆ Metric.closedBall 0 R :=
    hR0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hfcomp : IsCompact (frontier (normLeOne K)) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_normLeOne K).closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨U0, hU0⟩ := isBounded_iff_forall_norm_le.mp (isCompact_compactSet K).isBounded
  have hU0nn : 0 ≤ U0 := by
    have h := hU0 0 (zero_mem_compactSet K)
    simpa using h
  set U := U0 + R with hUdef
  have hUnn : 0 ≤ U := add_nonneg hU0nn hRpos.le
  have hPhi : ∀ p ∈ normAtAllPlaces '' frontier (normLeOne K), p ∈ compactSet K := by
    rintro p ⟨x, hx, rfl⟩
    exact closure_normLeOne_subset K (frontier_subset_closure hx)
  have hcoordU0 : ∀ p ∈ compactSet K, ∀ w, p w ≤ U0 := by
    intro p hp w
    calc p w ≤ ‖p w‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖p‖ := norm_le_pi_norm p w
      _ ≤ U0 := hU0 p hp
  obtain ⟨Ct, hCt0, hCt⟩ := volume_normAtAllPlaces_image_frontier_add_closedBall_le (K := K)
  have hXRcomp : IsCompact ((normAtAllPlaces '' frontier (normLeOne K))
      + Metric.closedBall 0 R) :=
    (hfcomp.image_of_continuousOn
      (continuous_normAtAllPlaces K).continuousOn).add (isCompact_closedBall 0 R)
  have hXRfin : volume ((normAtAllPlaces '' frontier (normLeOne K))
      + Metric.closedBall 0 R) ≠ ⊤ :=
    hXRcomp.measure_lt_top.ne
  set PcR : ℝ := (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K with hPcRdef
  have hPcRnn : 0 ≤ PcR :=
    mul_nonneg (pow_nonneg (by norm_num) _)
      (pow_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) _)
  set VtoR : ℝ := (volume ((normAtAllPlaces '' frontier (normLeOne K))
    + Metric.closedBall 0 R)).toReal with hVdef
  have hVnn : 0 ≤ VtoR := ENNReal.toReal_nonneg
  set Cfin : ℝ := PcR * U ^ (Fintype.card {w : InfinitePlace K // IsComplex w})
    * (Ct * R + VtoR * R) with hCfindef
  have hCfinnn : 0 ≤ Cfin :=
    mul_nonneg (mul_nonneg hPcRnn (pow_nonneg hUnn _))
      (add_nonneg (mul_nonneg hCt0 hRpos.le) (mul_nonneg hVnn hRpos.le))
  refine ⟨Cfin, hCfinnn, fun ε hε => ?_⟩
  obtain ⟨hεpos, hε1⟩ := hε
  set δ := ε * R with hδdef
  have hδpos : 0 < δ := mul_pos hεpos hRpos
  have hδR : δ ≤ R := by
    rw [hδdef]
    calc ε * R ≤ 1 * R := mul_le_mul_of_nonneg_right hε1 hRpos.le
      _ = R := one_mul _
  set X : Set (realSpace K) :=
    (normAtAllPlaces '' frontier (normLeOne K)) + Metric.closedBall 0 δ with hXdef
  have hXcomp : IsCompact X :=
    (hfcomp.image_of_continuousOn
      (continuous_normAtAllPlaces K).continuousOn).add (isCompact_closedBall 0 δ)
  set A : Set (mixedSpace K) := normAtAllPlaces ⁻¹' X with hAdef
  have htubeA : frontier (normLeOne K) + ε • B ⊆ A := by
    rintro z ⟨x, hx, c, hc, rfl⟩
    obtain ⟨b, hb, rfl⟩ := hc
    have hbR : ‖b‖ ≤ R := by
      have h := hBR hb
      simpa [Metric.mem_closedBall, dist_eq_norm] using h
    have hdist : dist (normAtAllPlaces (x + ε • b)) (normAtAllPlaces x) ≤ δ := by
      calc dist (normAtAllPlaces (x + ε • b)) (normAtAllPlaces x)
          ≤ dist (x + ε • b) x := dist_normAtAllPlaces_le
        _ = ε * ‖b‖ := by
            rw [dist_eq_norm]
            simp [add_sub_cancel_left, _root_.norm_smul, Real.norm_eq_abs, abs_of_pos hεpos]
        _ ≤ ε * R := mul_le_mul_of_nonneg_left hbR hεpos.le
        _ = δ := rfl
    show normAtAllPlaces (x + ε • b) ∈ X
    refine ⟨normAtAllPlaces x, ⟨x, hx, rfl⟩,
      normAtAllPlaces (x + ε • b) - normAtAllPlaces x, ?_, by abel⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, ← dist_eq_norm]
    exact hdist
  have hAmeas : MeasurableSet A :=
    hXcomp.measurableSet.preimage (continuous_normAtAllPlaces K).measurable
  have hAstable : normAtAllPlaces ⁻¹' (normAtAllPlaces '' A) = A := by
    apply subset_antisymm
    · rintro z ⟨y, hy, hyz⟩
      show normAtAllPlaces z ∈ X
      rw [← hyz]
      exact hy
    · intro z hz
      exact ⟨z, hz, rfl⟩
  have hvolA := volume_eq_two_pow_mul_two_pi_pow_mul_integral hAstable hAmeas
  set cardC := Fintype.card {w : InfinitePlace K // IsComplex w} with hcardCdef
  have hInt2 : (∫⁻ x in X, ∏ w : {w : InfinitePlace K // IsComplex w},
        ENNReal.ofReal (x w.1))
      ≤ (ENNReal.ofReal U) ^ cardC * volume X := by
    calc (∫⁻ x in X, ∏ w : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (x w.1))
        ≤ ∫⁻ _x in X, (ENNReal.ofReal U) ^ cardC := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hXcomp.measurableSet] with x hx
          obtain ⟨p, hp, b, hb, rfl⟩ := hx
          have hbR : ‖b‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
          calc ∏ w : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal ((p + b) w.1)
              ≤ ∏ _w : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal U := by
                apply Finset.prod_le_prod
                intro w _
                apply ENNReal.ofReal_le_ofReal
                have h1 : p w.1 ≤ U0 := hcoordU0 p (hPhi p hp) w.1
                have h2 : b w.1 ≤ δ := by
                  calc b w.1 ≤ ‖b w.1‖ := by
                        rw [Real.norm_eq_abs]; exact le_abs_self _
                    _ ≤ ‖b‖ := norm_le_pi_norm b w.1
                    _ ≤ δ := hbR
                simp only [Pi.add_apply]
                linarith [h1, h2, hδR]
            _ = (ENNReal.ofReal U) ^ cardC := by
                rw [Finset.prod_const, Finset.card_univ]
      _ = (ENNReal.ofReal U) ^ cardC * volume X := by
          rw [lintegral_const, MeasureTheory.Measure.restrict_apply_univ]
  have hXvol : volume X
      ≤ ENNReal.ofReal ((Ct * R + VtoR * R) * ε) := by
    by_cases hδ1 : δ ≤ 1
    · have hδmem : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hδpos, hδ1⟩
      refine le_trans (hCt δ hδmem) (ENNReal.ofReal_le_ofReal ?_)
      calc Ct * δ = (Ct * R) * ε := by rw [hδdef]; ring
        _ ≤ (Ct * R + VtoR * R) * ε :=
            mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right (mul_nonneg hVnn hRpos.le)) hεpos.le
    · have hδ1' : (1 : ℝ) < δ := not_le.mp hδ1
      have hXsub : X ⊆ (normAtAllPlaces '' frontier (normLeOne K))
          + Metric.closedBall 0 R := by
        intro z hz
        obtain ⟨p, hp, b, hb, rfl⟩ := hz
        exact ⟨p, hp, b, Metric.closedBall_subset_closedBall hδR hb, rfl⟩
      calc volume X
          ≤ volume ((normAtAllPlaces '' frontier (normLeOne K))
              + Metric.closedBall 0 R) := measure_mono hXsub
        _ = ENNReal.ofReal VtoR := (ENNReal.ofReal_toReal hXRfin).symm
        _ ≤ ENNReal.ofReal ((Ct * R + VtoR * R) * ε) := by
            apply ENNReal.ofReal_le_ofReal
            calc VtoR = VtoR * 1 := (mul_one _).symm
              _ ≤ VtoR * δ := mul_le_mul_of_nonneg_left hδ1'.le hVnn
              _ = VtoR * R * ε := by rw [hδdef]; ring
              _ ≤ (Ct * R + VtoR * R) * ε :=
                  mul_le_mul_of_nonneg_right
                    (le_add_of_nonneg_left (mul_nonneg hCt0 hRpos.le)) hεpos.le
  have hPc : (2 : ℝ≥0∞) ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K
      = ENNReal.ofReal PcR := by
    rw [hPcRdef, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ nrRealPlaces K),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_pow (mul_nonneg (by norm_num) Real.pi_pos.le), ENNReal.ofReal_ofNat]
  have hTubeENN : volume (frontier (normLeOne K) + ε • B)
      ≤ ENNReal.ofReal (Cfin * ε) := by
    calc volume (frontier (normLeOne K) + ε • B)
        ≤ volume A := measure_mono htubeA
      _ = (2 : ℝ≥0∞) ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K
          * ∫⁻ x in normAtAllPlaces '' A,
            ∏ w : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (x w.1) := hvolA
      _ ≤ (2 : ℝ≥0∞) ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K
          * ((ENNReal.ofReal U) ^ cardC * volume X) :=
          mul_le_mul le_rfl
            ((lintegral_mono_set (Set.image_preimage_subset _ _)).trans hInt2) zero_le zero_le
      _ ≤ (2 : ℝ≥0∞) ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K
          * ((ENNReal.ofReal U) ^ cardC
            * ENNReal.ofReal ((Ct * R + VtoR * R) * ε)) :=
          mul_le_mul le_rfl
            (mul_le_mul le_rfl hXvol zero_le zero_le) zero_le zero_le
      _ = ENNReal.ofReal (Cfin * ε) := by
          rw [hPc, ← ENNReal.ofReal_pow hUnn, ← mul_assoc,
            ← ENNReal.ofReal_mul hPcRnn,
            ← ENNReal.ofReal_mul
              (mul_nonneg hPcRnn (pow_nonneg hUnn _) :
                (0 : ℝ) ≤ PcR * U ^ cardC)]
          congr 1
          rw [hCfindef, hcardCdef]
          ring
  calc volume.real (frontier (normLeOne K) + ε • B)
      = (volume (frontier (normLeOne K) + ε • B)).toReal := measureReal_def volume _
    _ ≤ (ENNReal.ofReal (Cfin * ε)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hTubeENN
    _ = Cfin * ε := ENNReal.toReal_ofReal (mul_nonneg hCfinnn hεpos.le)

/-- **Headline (unconditional).** For every bounded `B ⊆ mixedSpace K`
and every `t ≥ 1`,
`volume.real (frontier (t • normLeOne K) + B) ≤ C * t^(d-1)` with
`d = finrank ℚ K`: the one-scale bound of
`normLeOneFrontierTubeHyp_of_isBounded` fed through the unconditional
scaling reduction of §1. -/
theorem normLeOne_frontier_tube_bound {B : Set (mixedSpace K)}
    (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ici (1 : ℝ),
      volume.real (frontier (t • normLeOne K) + B)
        ≤ C * t ^ (Module.finrank ℚ K - 1) :=
  exists_measureReal_frontier_smul_normLeOne_add_le_of_hyp
    (normLeOneFrontierTubeHyp_of_isBounded hB)

end Pieces

end

end ProofGen.Erdos479.Phase89
