module

public import ProofGen.Erdos479.Phase257Orbit3DOF

/-!
# Erdős Problem 479: Phase 258 — base-2 first-moment capstone

Formalises the corrected capstone of `research/wave17/CAPSTONE_BASE2.md`
(building on `WALL_base2_R2.md` Item A).

**Correction recorded here.** The earlier memo's STEP 5 inequality
`|res| ≤ 3·(1/ℓ)|res|` for `ℓ ≥ 3` is false (witness `ℓ = 5`, `|res| = 1`:
`1 ≤ 3/5` fails). The diagonal deviation in `KummerSignedRemainderTwo` is
**unweighted**, so the capstone below uses the unweighted interaction
remainder `InteractionRemainderTwo`; the memo-literal weighted version is kept
only as the strictly weaker companion `InteractionRemainderTwoWeighted`
(derived from the unweighted one).

Main results:

* `levelDevTwo_eq_interactionResTwo_add_marginals`: the exact ring identity
  `L_{ℓ,ℓ} − N/ℓ² = res + (u + v)/ℓ`;
* `axisRemainderTwoWeighted_of_axis_apLevel`: weighted-axis conversion;
* `kummerSignedRemainderTwo_of_weightedAxis_interaction_apLevel`: the diagonal
  half from weighted axis + unweighted interaction + AP;
* `FullKummerRemainderTwo_of_axis_interaction_apLevel` (capstone) and
  `interactionRemainderTwo_of_kummerSigned_weightedAxis_apLevel` (converse);
* `interactionRemainderTwoWeighted_of_interactionRemainderTwo`: the weighted
  companion is weaker.

The analytic inputs `AxisRemainderTwo`, `InteractionRemainderTwo` and
`APLevelDevTwo` remain named open hypotheses; nothing here proves them.
Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. First-moment hypotheses -/

/-- **Interaction remainder hypothesis (corrected, unweighted)**: the
level-summed absolute interaction residual is `O(X/log²X)`. This is the form
needed by the diagonal estimate; the memo-literal weighted version below is
strictly weaker. -/
def InteractionRemainderTwo (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X, |interactionResTwo k X ℓ|) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- Memo-literal weighted interaction remainder (weaker companion; follows
from `InteractionRemainderTwo` since `1/ℓ ≤ 1` on `levelRangeTwo X`). -/
def InteractionRemainderTwoWeighted (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      (1 / (ℓ : ℝ)) * |interactionResTwo k X ℓ|) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- Level-summed `1/ℓ`-weighted axis marginal deviations are `O(X/log²X)`. -/
def AxisRemainderTwoWeighted (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X,
      (1 / (ℓ : ℝ)) *
        (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-! ## 2. The exact ring identity -/

/-- Exact rearrangement of the `(1,1)`-cell: the diagonal deviation from the
AP mean is the interaction residual plus the mean of the two axis marginals,
`L_{ℓ,ℓ} − N/ℓ² = res + (u + v)/ℓ`. Pure algebra over the Phase 257
definitions. -/
theorem levelDevTwo_eq_interactionResTwo_add_marginals {X ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℤ} :
    (levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 =
      interactionResTwo k X ℓ +
        (axisDevTwoLeft k X ℓ + axisDevTwoRight k X ℓ) / (ℓ : ℝ) := by
  unfold interactionResTwo axisDevTwoLeft axisDevTwoRight
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  field_simp
  ring

/-! ## 3. Weighted axis from unweighted axis + AP -/

/-- **Weighted axis conversion.** The unweighted axis remainder together with
the AP centre bound implies the `1/ℓ`-weighted axis remainder: on
`levelRangeTwo X` one has `1/ℓ ≤ 1/3`, and each axis marginal is bounded by the
corresponding level deviation plus the AP centre gap. -/
theorem axisRemainderTwoWeighted_of_axis_apLevel {k : ℤ} (hHr : HrAll k)
    (hAx : AxisRemainderTwo k) (hAP : APLevelDevTwo k) :
    AxisRemainderTwoWeighted k := by
  obtain ⟨CAx, hCAx, XAx, hAxb⟩ := hAx
  obtain ⟨Cap, hCap, Xap, hGapb⟩ := APCentreSum_of_APLevelDevTwo hHr hAP
  refine ⟨(1 / 3) * CAx + (1 / 3) * Cap, by positivity, max XAx Xap, fun X hX => ?_⟩
  have hXAx : XAx ≤ X := le_trans (le_max_left _ _) hX
  have hXap : Xap ≤ X := le_trans (le_max_right _ _) hX
  let G : ℕ → ℝ := fun ℓ =>
    |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)|
      + |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|
      + |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|
  have hGX : (∑ ℓ ∈ levelRangeTwo X, G ℓ) ≤
      Cap * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hGapb X hXap
  have hterm : ∀ ℓ ∈ levelRangeTwo X,
      (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|) ≤
        (1 / 3) * (|(levelCountTwo k X ℓ 1 : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
          |(levelCountTwo k X 1 ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) +
        (1 / 3) * G ℓ := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
    have h3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
    have hinv : (1 / (ℓ : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hℓpos (by norm_num)]
      nlinarith
    -- Left marginal: `u = (L_{ℓ,1} − π/F_L) + (π/F_L − N/ℓ)`.
    have hu : |axisDevTwoLeft k X ℓ| ≤
        |(levelCountTwo k X ℓ 1 : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
        |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| := by
      unfold axisDevTwoLeft
      have hEq : (levelCountTwo k X ℓ 1 : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) =
          ((levelCountTwo k X ℓ 1 : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)) +
            ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) -
              ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) := by ring
      rw [hEq]
      calc |((levelCountTwo k X ℓ 1 : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)) +
              ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) -
                ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ))|
          ≤ |(levelCountTwo k X ℓ 1 : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
              |(Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ) -
                ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)| := abs_add_le _ _
        _ = |(levelCountTwo k X ℓ 1 : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
              |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| := by
            rw [abs_sub_comm ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ))
              (((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ))]
    -- Right marginal: same with `K2MN 1 ℓ k` and `levelCountTwo k X 1 ℓ`.
    have hv : |axisDevTwoRight k X ℓ| ≤
        |(levelCountTwo k X 1 ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| +
        |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| := by
      unfold axisDevTwoRight
      have hEq : (levelCountTwo k X 1 ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) =
          ((levelCountTwo k X 1 ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)) +
            ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ) -
              ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) := by ring
      rw [hEq]
      calc |((levelCountTwo k X 1 ℓ : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)) +
              ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ) -
                ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ))|
          ≤ |(levelCountTwo k X 1 ℓ : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| +
              |(Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ) -
                ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)| := abs_add_le _ _
        _ = |(levelCountTwo k X 1 ℓ : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| +
              |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| := by
            rw [abs_sub_comm ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ))
              (((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ))]
    have hcomb : |axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ| ≤
        (|(levelCountTwo k X ℓ 1 : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
          |(levelCountTwo k X 1 ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) +
        (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
          |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) := by
      linarith [hu, hv]
    -- The two AP centre gaps of the axes are bounded by the full AP bracket `G`.
    have hpair : (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
          |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) ≤ G ℓ := by
      dsimp only [G]
      have hdiag : 0 ≤ |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| := abs_nonneg _
      linarith
    calc (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)
        ≤ (1 / 3) * ((|(levelCountTwo k X ℓ 1 : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
            |(levelCountTwo k X 1 ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) +
          (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
            |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)) :=
          mul_le_mul hinv hcomb (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      _ = (1 / 3) * (|(levelCountTwo k X ℓ 1 : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
            |(levelCountTwo k X 1 ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)
          + (1 / 3) * (|((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
            |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) := by ring
      _ ≤ (1 / 3) * (|(levelCountTwo k X ℓ 1 : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
            |(levelCountTwo k X 1 ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|)
          + (1 / 3) * G ℓ := by
          have h := mul_le_mul_of_nonneg_left hpair (by norm_num : (0 : ℝ) ≤ 1 / 3)
          linarith
  calc (∑ ℓ ∈ levelRangeTwo X,
        (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|))
      ≤ ∑ ℓ ∈ levelRangeTwo X,
          ((1 / 3) * (|(levelCountTwo k X ℓ 1 : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
            |(levelCountTwo k X 1 ℓ : ℝ) -
              (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|) +
          (1 / 3) * G ℓ) := Finset.sum_le_sum hterm
    _ = (1 / 3) * (∑ ℓ ∈ levelRangeTwo X,
            (|(levelCountTwo k X ℓ 1 : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| +
              |(levelCountTwo k X 1 ℓ : ℝ) -
                (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|))
        + (1 / 3) * (∑ ℓ ∈ levelRangeTwo X, G ℓ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 / 3) * (CAx * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)
          + (1 / 3) * (Cap * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hAxb X hXAx) (by norm_num))
          (mul_le_mul_of_nonneg_left hGX (by norm_num))
    _ = ((1 / 3) * CAx + (1 / 3) * Cap) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-! ## 4. The diagonal half -/

/-- **Diagonal half from weighted axis + unweighted interaction + AP.** The
signed diagonal deviation is split through the AP mean `N/ℓ²`; the ring
identity bounds the first piece by `|res| + (|u| + |v|)/ℓ` and `G` bounds the
AP centre gap. -/
theorem kummerSignedRemainderTwo_of_weightedAxis_interaction_apLevel {k : ℤ}
    (hHr : HrAll k) (hAxW : AxisRemainderTwoWeighted k)
    (hInt : InteractionRemainderTwo k) (hAP : APLevelDevTwo k) :
    KummerSignedRemainderTwo k := by
  obtain ⟨CInt, hCInt, XInt, hIntb⟩ := hInt
  obtain ⟨CAxW, hCAxW, XAxW, hAxWb⟩ := hAxW
  obtain ⟨Cap, hCap, Xap, hGapb⟩ := APCentreSum_of_APLevelDevTwo hHr hAP
  refine ⟨CInt + CAxW + Cap, by positivity, max (max XInt XAxW) Xap, fun X hX => ?_⟩
  have hXInt : XInt ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXAxW : XAxW ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXap : Xap ≤ X := le_trans (le_max_right _ _) hX
  let G : ℕ → ℝ := fun ℓ =>
    |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)|
      + |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|
      + |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|
  have hGX : (∑ ℓ ∈ levelRangeTwo X, G ℓ) ≤
      Cap * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hGapb X hXap
  have hterm : ∀ ℓ ∈ levelRangeTwo X,
      kummerSignedDevTwo k X ℓ ≤
        |interactionResTwo k X ℓ|
        + (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)
        + G ℓ := by
    intro ℓ hℓ
    obtain ⟨-, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
    -- Split through the AP centre `N/ℓ²`.
    have hsplit : kummerSignedDevTwo k X ℓ ≤
        |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2| +
        |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| := by
      unfold kummerSignedDevTwo
      exact abs_sub_le _ _ _
    -- Ring identity + triangle inequality for the first piece.
    have hring := levelDevTwo_eq_interactionResTwo_add_marginals hℓp.pos.ne' (X := X) (k := k)
    have hB : |(levelCountTwo k X ℓ ℓ : ℝ) -
          ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2| ≤
        |interactionResTwo k X ℓ| +
          (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|) := by
      rw [hring]
      calc |interactionResTwo k X ℓ +
              (axisDevTwoLeft k X ℓ + axisDevTwoRight k X ℓ) / (ℓ : ℝ)|
          ≤ |interactionResTwo k X ℓ| +
              |(axisDevTwoLeft k X ℓ + axisDevTwoRight k X ℓ) / (ℓ : ℝ)| := abs_add_le _ _
        _ = |interactionResTwo k X ℓ| +
              (1 / (ℓ : ℝ)) * |axisDevTwoLeft k X ℓ + axisDevTwoRight k X ℓ| := by
            rw [abs_div, abs_of_pos hℓpos]
            ring
        _ ≤ |interactionResTwo k X ℓ| +
              (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|) := by
            have hsum := abs_add_le (axisDevTwoLeft k X ℓ) (axisDevTwoRight k X ℓ)
            have hmul := mul_le_mul_of_nonneg_left hsum
              (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))
            linarith
    -- The diagonal AP centre gap is a summand of `G`.
    have hGd : |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)| ≤ G ℓ := by
      dsimp only [G]
      have h1 : 0 ≤ |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| := abs_nonneg _
      have h2 : 0 ≤ |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
          (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| := abs_nonneg _
      linarith
    linarith [hsplit, hB, hGd]
  calc (∑ ℓ ∈ levelRangeTwo X, kummerSignedDevTwo k X ℓ)
      ≤ ∑ ℓ ∈ levelRangeTwo X,
          (|interactionResTwo k X ℓ|
            + (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)
            + G ℓ) := Finset.sum_le_sum hterm
    _ = (∑ ℓ ∈ levelRangeTwo X, |interactionResTwo k X ℓ|)
        + (∑ ℓ ∈ levelRangeTwo X,
            (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|))
        + (∑ ℓ ∈ levelRangeTwo X, G ℓ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ CInt * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          + CAxW * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          + Cap * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (add_le_add (hIntb X hXInt) (hAxWb X hXAxW)) hGX
    _ = (CInt + CAxW + Cap) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-! ## 5. Capstone and converse -/

/-- **Main theorem (Phase 258, corrected).** Unweighted axis, unweighted
interaction and AP imply the full base-2 Kummer remainder. -/
theorem FullKummerRemainderTwo_of_axis_interaction_apLevel {k : ℤ}
    (hHr : HrAll k) (hAx : AxisRemainderTwo k)
    (hInt : InteractionRemainderTwo k) (hAP : APLevelDevTwo k) :
    FullKummerRemainderTwo k :=
  ⟨kummerSignedRemainderTwo_of_weightedAxis_interaction_apLevel hHr
      (axisRemainderTwoWeighted_of_axis_apLevel hHr hAx hAP) hInt hAP, hAx⟩

/-- **Converse (calibration).** From the diagonal remainder, weighted axis and
AP, the unweighted interaction remainder follows; thus
`KummerSignedRemainderTwo` and `InteractionRemainderTwo` are equivalent modulo
`{AxisRemainderTwoWeighted, APLevelDevTwo}`. -/
theorem interactionRemainderTwo_of_kummerSigned_weightedAxis_apLevel {k : ℤ}
    (hHr : HrAll k) (hK : KummerSignedRemainderTwo k)
    (hAxW : AxisRemainderTwoWeighted k) (hAP : APLevelDevTwo k) :
    InteractionRemainderTwo k := by
  obtain ⟨CK, hCK, XK, hKb⟩ := hK
  obtain ⟨CAxW, hCAxW, XAxW, hAxWb⟩ := hAxW
  obtain ⟨Cap, hCap, Xap, hGapb⟩ := APCentreSum_of_APLevelDevTwo hHr hAP
  refine ⟨CK + CAxW + Cap, by positivity, max (max XK XAxW) Xap, fun X hX => ?_⟩
  have hXK : XK ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXAxW : XAxW ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXap : Xap ≤ X := le_trans (le_max_right _ _) hX
  let G : ℕ → ℝ := fun ℓ =>
    |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2 -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)|
      + |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)|
      + |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
        (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)|
  have hGX : (∑ ℓ ∈ levelRangeTwo X, G ℓ) ≤
      Cap * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hGapb X hXap
  have hterm : ∀ ℓ ∈ levelRangeTwo X,
      |interactionResTwo k X ℓ| ≤
        kummerSignedDevTwo k X ℓ
        + (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)
        + G ℓ := by
    intro ℓ hℓ
    obtain ⟨-, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
    have hring := levelDevTwo_eq_interactionResTwo_add_marginals hℓp.pos.ne' (X := X) (k := k)
    -- `res = (L_{ℓ,ℓ} − N/ℓ²) − (u + v)/ℓ`.
    have hres : |interactionResTwo k X ℓ| ≤
        |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2|
        + (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|) := by
      have hEq : interactionResTwo k X ℓ =
          ((levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) -
            (axisDevTwoLeft k X ℓ + axisDevTwoRight k X ℓ) / (ℓ : ℝ) := by linarith
      rw [hEq]
      have htri : |((levelCountTwo k X ℓ ℓ : ℝ) -
              ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) -
            (axisDevTwoLeft k X ℓ + axisDevTwoRight k X ℓ) / (ℓ : ℝ)| ≤
          |(levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2| +
            |(axisDevTwoLeft k X ℓ + axisDevTwoRight k X ℓ) / (ℓ : ℝ)| := by
        simpa using abs_sub_le
          ((levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2)
          0 ((axisDevTwoLeft k X ℓ + axisDevTwoRight k X ℓ) / (ℓ : ℝ))
      refine le_trans htri ?_
      have hdiv : |(axisDevTwoLeft k X ℓ + axisDevTwoRight k X ℓ) / (ℓ : ℝ)| =
          (1 / (ℓ : ℝ)) * |axisDevTwoLeft k X ℓ + axisDevTwoRight k X ℓ| := by
        rw [abs_div, abs_of_pos hℓpos]
        ring
      rw [hdiv]
      have hsum := abs_add_le (axisDevTwoLeft k X ℓ) (axisDevTwoRight k X ℓ)
      have hmul := mul_le_mul_of_nonneg_left hsum
        (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))
      linarith
    have hLdev : |(levelCountTwo k X ℓ ℓ : ℝ) -
          ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2| ≤
        kummerSignedDevTwo k X ℓ + G ℓ := by
      -- `|L − N/ℓ²| ≤ |L − π/F_D| + |π/F_D − N/ℓ²|`.
      have htri := abs_sub_le ((levelCountTwo k X ℓ ℓ : ℝ))
        ((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ))
        (((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2)
      have h1 : |((Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)) -
            ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2| ≤ G ℓ := by
        rw [abs_sub_comm]
        dsimp only [G]
        have hA : 0 ≤ |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ 1 k) : ℝ)| := abs_nonneg _
        have hB : 0 ≤ |((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) -
            (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN 1 ℓ k) : ℝ)| := abs_nonneg _
        linarith
      unfold kummerSignedDevTwo
      linarith [htri, h1]
    linarith [hres, hLdev]
  calc (∑ ℓ ∈ levelRangeTwo X, |interactionResTwo k X ℓ|)
      ≤ ∑ ℓ ∈ levelRangeTwo X,
          (kummerSignedDevTwo k X ℓ
            + (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|)
            + G ℓ) := Finset.sum_le_sum hterm
    _ = (∑ ℓ ∈ levelRangeTwo X, kummerSignedDevTwo k X ℓ)
        + (∑ ℓ ∈ levelRangeTwo X,
            (1 / (ℓ : ℝ)) * (|axisDevTwoLeft k X ℓ| + |axisDevTwoRight k X ℓ|))
        + (∑ ℓ ∈ levelRangeTwo X, G ℓ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ CK * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          + CAxW * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          + Cap * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (add_le_add (hKb X hXK) (hAxWb X hXAxW)) hGX
    _ = (CK + CAxW + Cap) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- The memo-literal weighted interaction remainder is weaker than the
corrected unweighted one (`1/ℓ ≤ 1` on `levelRangeTwo X`). -/
theorem interactionRemainderTwoWeighted_of_interactionRemainderTwo {k : ℤ}
    (h : InteractionRemainderTwo k) : InteractionRemainderTwoWeighted k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => le_trans ?_ (hb X hX)⟩
  apply Finset.sum_le_sum
  intro ℓ hℓ
  obtain ⟨-, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
  have hinv : (1 / (ℓ : ℝ)) ≤ 1 := by
    rw [div_le_one hℓpos]
    exact_mod_cast hℓp.one_lt.le
  calc (1 / (ℓ : ℝ)) * |interactionResTwo k X ℓ|
      ≤ 1 * |interactionResTwo k X ℓ| :=
        mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
    _ = |interactionResTwo k X ℓ| := one_mul _

end ProofGen.Erdos479
