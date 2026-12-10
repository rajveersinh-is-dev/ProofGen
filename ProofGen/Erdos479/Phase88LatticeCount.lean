module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Erdős Problem 479: Phase 88 — Quantitative lattice-counting sandwich

Davenport-type two-sided bound for the number of lattice points in a
bounded set, with explicit frontier-thickening error.  This is the
generic geometric ingredient toward an eventual
`IdealCountingHyp K (1 - (finrank ℚ K)⁻¹)`: for a `ℤ`-lattice `L` in a
finite-dimensional real normed space `E` with fundamental domain `F`
(`μ F = covolume L` for any Haar `μ`), and any bounded `S ⊆ E`,

* (upper) `card (S ∩ L) · μ F ≤ μ (S + F)`,
* (lower) `μ (erosion S F) ≤ card (S ∩ L) · μ F`, where
  `erosion S F = {y | ∀ f ∈ F, y - f ∈ S}`,
* (difference, for convex `F` with `0 ∈ F`)
  `|card (S ∩ L) · covolume L μ - μ.real S| ≤ μ.real (frontier S + (F - F))`.

The upper bound tiles `S` by the translates `x +ᵥ F` over `x ∈ S ∩ L`
(pairwise a.e. disjoint by the fundamental-domain property); the lower
bound uses that the same tiles cover the erosion a.e.  The difference
bound comes from the segment-crossing inclusions
`S + F ⊆ S ∪ (frontier S + (F - F))` and
`S ⊆ erosion S F ∪ (frontier S + (F - F))`.

No measurability hypothesis on `S` is needed (all measure inequalities
are outer-measure manipulations against the null-measurable translates
of `F`).  Mathlib's `ZLattice.covolume.tendsto_card_div_pow''` etc. give
the asymptotic version under a null-frontier hypothesis; the point here
is the non-asymptotic sandwich with an explicit error term.
-/

@[expose] public section

namespace ProofGen.Erdos479.Phase88

open MeasureTheory Set
open scoped Pointwise Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [Measure.IsAddHaarMeasure μ]
variable {G : AddSubgroup E} [DiscreteTopology G]
variable {F S : Set E}

/-- The erosion of `S` by `F` on the lattice-point side: the points whose
entire tile preimage under every fundamental-domain shift stays in `S`.
These points are covered (a.e.) by the tiles `x +ᵥ F` with `x ∈ S ∩ G`. -/
def latticeErosion (S F : Set E) : Set E := {y | ∀ f ∈ F, y - f ∈ S}

@[simp]
theorem mem_latticeErosion {y : E} : y ∈ latticeErosion S F ↔ ∀ f ∈ F, y - f ∈ S := Iff.rfl

/-- A segment from a point of `closure S` to a point outside `interior S`
meets the frontier.  Proof: otherwise the (preconnected) segment would lie
in one of the two disjoint open sets `interior S`, `(closure S)ᶜ`. -/
theorem exists_mem_frontier_segment {s : Set E} {a b : E}
    (ha : a ∈ closure s) (hb : b ∉ interior s) :
    ∃ z ∈ frontier s, z ∈ segment ℝ a b := by
  by_contra h
  push Not at h
  have hcover : segment ℝ a b ⊆ interior s ∪ (closure s)ᶜ := by
    intro x hx
    by_cases hxint : x ∈ interior s
    · exact Or.inl hxint
    · refine Or.inr ?_
      by_contra hxclos
      have hxclos' : x ∈ closure s := by simpa using hxclos
      exact h x ⟨hxclos', hxint⟩ hx
  have hdisj : Disjoint (interior s) (closure s)ᶜ := by
    rw [Set.disjoint_left]
    intro x hx hx2
    exact hx2 (interior_subset_closure hx)
  rcases (convex_segment a b).isPreconnected.subset_or_subset isOpen_interior
      isClosed_closure.isOpen_compl hdisj hcover with hsub | hsub
  · exact hb (hsub (right_mem_segment ℝ a b))
  · exact (hsub (left_mem_segment ℝ a b)) ha

/-- A radial shrink of a point of a convex set containing `0` lies in
`F - F` (as `t • f - 0`). -/
theorem smul_mem_sub_self_of_convex (hF : Convex ℝ F) (h0 : (0 : E) ∈ F) {f : E} (hf : f ∈ F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • f ∈ F - F := by
  have hseg : t • f ∈ segment ℝ (0 : E) f :=
    ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by simp⟩
  have hmem : t • f ∈ F := hF.segment_subset h0 hf hseg
  exact Set.mem_sub.mpr ⟨t • f, hmem, 0, h0, sub_zero _⟩

/-- Minkowski sum inclusion: points of `S + F` outside `S` are reached from
a frontier point by a vector in `F - F` (segment crossing argument). -/
theorem add_subset_self_union_frontier_add_sub (hF : Convex ℝ F) (h0 : (0 : E) ∈ F) :
    S + F ⊆ S ∪ (frontier S + (F - F)) := by
  intro y hy
  obtain ⟨x, hx, f, hf, rfl⟩ := Set.mem_add.mp hy
  by_cases hyS : x + f ∈ S
  · exact Or.inl hyS
  · obtain ⟨z, hzF, hzseg⟩ := exists_mem_frontier_segment (s := S) (a := x) (b := x + f)
      (subset_closure hx) (fun hb => hyS (interior_subset hb))
    obtain ⟨a, b, ha, hb, hab, hz⟩ := hzseg
    have hb1 : b ≤ 1 := by linarith
    have hzb : z = x + b • f := by
      have he : a • x + b • (x + f) = (a + b) • x + b • f := by module
      rw [← hz, he, hab, one_smul]
    have hyz : (x + f) - z = a • f := by
      have ha1 : a = 1 - b := by linarith
      rw [hzb, ha1]
      module
    refine Or.inr (Set.mem_add.mpr ⟨z, hzF, a • f,
      smul_mem_sub_self_of_convex hF h0 hf ⟨ha, by linarith⟩, ?_⟩)
    rw [← hyz]; abel

/-- Covering inclusion: points of `S` outside the erosion are reached from
a frontier point by a vector in `F - F` (segment crossing argument). -/
theorem subset_latticeErosion_union_frontier_add_sub (hF : Convex ℝ F) (h0 : (0 : E) ∈ F) :
    S ⊆ latticeErosion S F ∪ (frontier S + (F - F)) := by
  intro y hy
  by_cases hyE : y ∈ latticeErosion S F
  · exact Or.inl hyE
  · rw [mem_latticeErosion] at hyE
    push Not at hyE
    obtain ⟨f, hf, hfy⟩ := hyE
    obtain ⟨z, hzF, hzseg⟩ := exists_mem_frontier_segment (s := S) (a := y) (b := y - f)
      (subset_closure hy) (fun hb => hfy (interior_subset hb))
    obtain ⟨a, b, ha, hb, hab, hz⟩ := hzseg
    have hb1 : b ≤ 1 := by linarith
    have hzb : z = y - b • f := by
      have he : a • y + b • (y - f) = (a + b) • y - b • f := by module
      rw [← hz, he, hab, one_smul]
    have hyz : y - z = b • f := by rw [hzb]; abel
    refine Or.inr (Set.mem_add.mpr ⟨z, hzF, b • f,
      smul_mem_sub_self_of_convex hF h0 hf ⟨hb, hb1⟩, ?_⟩)
    rw [← hyz]; abel

/-- Lattice points of a discrete subgroup in a bounded set are finite
(finite-dimensional normed spaces are proper). -/
theorem finite_inter_addSubgroup (hs : Bornology.IsBounded S) :
    Set.Finite (S ∩ (G : Set E)) :=
  Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs
    AddSubgroup.isClosed_of_discreteTopology

/-- Volume of a union of fundamental-domain translates indexed by an
injective family: pairwise a.e. disjoint, each of measure `μ F`. -/
theorem measure_iUnion_vadd_eq_natCard_mul (fund : IsAddFundamentalDomain G F μ)
    {A : Type*} [Finite A] {g : A → G} (hg : Function.Injective g) :
    μ (⋃ a, g a +ᵥ F) = (Nat.card A : ENNReal) * μ F := by
  have hpair : Pairwise fun a b : A => AEDisjoint μ (g a +ᵥ F) (g b +ᵥ F) := by
    intro a b hab
    exact fund.aedisjoint (fun h => hab (hg h))
  have hnull : ∀ a : A, NullMeasurableSet (g a +ᵥ F) μ :=
    fun a => fund.nullMeasurableSet.vadd (g a)
  rw [measure_iUnion₀ hpair hnull]
  haveI := Fintype.ofFinite A
  simp [measure_vadd, Nat.card_eq_fintype_card]

/-- **Upper bound (multiplicative form).** The tiles over lattice points of
`S` are pairwise a.e. disjoint and contained in `S + F`. -/
theorem ncard_mul_measure_le_measure_add (fund : IsAddFundamentalDomain G F μ)
    (hS : Bornology.IsBounded S) :
    ((S ∩ (G : Set E)).ncard : ENNReal) * μ F ≤ μ (S + F) := by
  have hfin := finite_inter_addSubgroup (G := G) hS
  haveI : Finite ↥(S ∩ (G : Set E)) := hfin
  have hg : Function.Injective (fun x : ↥(S ∩ (G : Set E)) => (⟨x.1, x.2.2⟩ : G)) := by
    intro x y h
    exact Subtype.ext (congrArg ((↑) : G → E) h)
  have hunion := measure_iUnion_vadd_eq_natCard_mul fund hg
  rw [← Nat.card_coe_set_eq, ← hunion]
  refine measure_mono (Set.iUnion_subset fun a y hy => ?_)
  have hf : (-(⟨a.1, a.2.2⟩ : G)) +ᵥ y ∈ F := Set.mem_vadd_set_iff_neg_vadd_mem.mp hy
  refine Set.mem_add.mpr ⟨(a : E), a.2.1, (-((⟨a.1, a.2.2⟩ : G) : E)) + y, ?_, by abel⟩
  simpa [AddSubgroup.vadd_def] using hf

/-- **Lower bound (multiplicative form).** The tiles over lattice points of
`S` cover the erosion a.e. (representation point `y = x + f` with
`x = y - f ∈ S`). -/
theorem measure_latticeErosion_le_ncard_mul (fund : IsAddFundamentalDomain G F μ)
    (hS : Bornology.IsBounded S) :
    μ (latticeErosion S F) ≤ ((S ∩ (G : Set E)).ncard : ENNReal) * μ F := by
  have hfin := finite_inter_addSubgroup (G := G) hS
  haveI : Finite ↥(S ∩ (G : Set E)) := hfin
  have hg : Function.Injective (fun x : ↥(S ∩ (G : Set E)) => (⟨x.1, x.2.2⟩ : G)) := by
    intro x y h
    exact Subtype.ext (congrArg ((↑) : G → E) h)
  have hunion := measure_iUnion_vadd_eq_natCard_mul fund hg
  rw [← Nat.card_coe_set_eq, ← hunion]
  refine measure_mono_ae ?_
  filter_upwards [fund.ae_covers] with y hy hyE
  obtain ⟨g0, hg0⟩ := hy
  have hfF : (g0 : E) + y ∈ F := by simpa [AddSubgroup.vadd_def] using hg0
  have hcS : y - ((g0 : E) + y) ∈ S := hyE _ hfF
  have hcG : y - ((g0 : E) + y) ∈ G := by
    have he : y - ((g0 : E) + y) = -((g0 : E)) := by abel
    rw [he]; exact neg_mem g0.2
  refine Set.mem_iUnion.mpr ⟨⟨y - ((g0 : E) + y), hcS, hcG⟩, ?_⟩
  have hmem := vadd_mem_vadd_set (a := (⟨y - ((g0 : E) + y), hcG⟩ : G)) hfF
  have hpt : (⟨y - ((g0 : E) + y), hcG⟩ : G) +ᵥ ((g0 : E) + y) = y := by
    rw [AddSubgroup.vadd_def]; exact sub_add_cancel _ _
  rwa [hpt] at hmem

/-- **Tiles-inside bound (inner erosion).** `latticeErosion S (-F)` is
`{x | x + F ⊆ S}`; the tiles over its lattice points lie inside `S`, so
`card (erosion ∩ G) · μ F ≤ μ S`. -/
theorem ncard_latticeErosion_neg_mul_measure_le (fund : IsAddFundamentalDomain G F μ)
    (h0F : (0 : E) ∈ F) (hSbd : Bornology.IsBounded S) :
    ((latticeErosion S (-F) ∩ (G : Set E)).ncard : ENNReal) * μ F ≤ μ S := by
  have hEsub : latticeErosion S (-F) ⊆ S := by
    intro y hy
    have h0 : (0 : E) ∈ -F := by simpa using h0F
    have := hy 0 h0
    simpa using this
  have hfin := finite_inter_addSubgroup (G := G) (hSbd.subset hEsub)
  haveI : Finite ↥(latticeErosion S (-F) ∩ (G : Set E)) := hfin
  have hg : Function.Injective
      (fun x : ↥(latticeErosion S (-F) ∩ (G : Set E)) => (⟨x.1, x.2.2⟩ : G)) := by
    intro x y h
    exact Subtype.ext (congrArg ((↑) : G → E) h)
  have hunion := measure_iUnion_vadd_eq_natCard_mul fund hg
  rw [← Nat.card_coe_set_eq, ← hunion]
  refine measure_mono (Set.iUnion_subset fun a y hy => ?_)
  have hf : (-(⟨a.1, a.2.2⟩ : G)) +ᵥ y ∈ F := Set.mem_vadd_set_iff_neg_vadd_mem.mp hy
  have hfF : (-(a : E)) + y ∈ F := by simpa [AddSubgroup.vadd_def] using hf
  have hmem := a.2.1 (-(-(a : E) + y)) (by simpa using hfF)
  have hy_eq : y = (a : E) - (-(-(a : E) + y)) := by abel
  rw [hy_eq]
  exact hmem

/-- **Quantitative sandwich (real form).** For convex `F` with `0 ∈ F`,
`|card (S ∩ G) · μ.real F - μ.real S| ≤ μ.real (frontier S + (F - F))`. -/
theorem abs_ncard_mul_measureReal_sub_le (fund : IsAddFundamentalDomain G F μ)
    (hF : Convex ℝ F) (h0F : (0 : E) ∈ F) (hFbd : Bornology.IsBounded F)
    (hSbd : Bornology.IsBounded S) :
    |((S ∩ (G : Set E)).ncard : ℝ) * μ.real F - μ.real S|
      ≤ μ.real (frontier S + (F - F)) := by
  have hFfin : μ F ≠ ⊤ := hFbd.measure_lt_top.ne
  have hSfin : μ S ≠ ⊤ := hSbd.measure_lt_top.ne
  have hTbd : Bornology.IsBounded (frontier S + (F - F)) :=
    ((hSbd.closure).subset frontier_subset_closure).add (hFbd.sub hFbd)
  have hTfin : μ (frontier S + (F - F)) ≠ ⊤ := hTbd.measure_lt_top.ne
  have hSFfin : μ (S + F) ≠ ⊤ := (hSbd.add hFbd).measure_lt_top.ne
  have hEsub : latticeErosion S F ⊆ S := by
    intro y hy
    have := hy 0 h0F
    simpa using this
  have hEfin : μ (latticeErosion S F) ≠ ⊤ :=
    ne_top_of_le_ne_top hSfin (measure_mono hEsub)
  -- upper real bound
  have hupR : ((S ∩ (G : Set E)).ncard : ℝ) * μ.real F ≤ μ.real (S + F) := by
    have h := ncard_mul_measure_le_measure_add fund hSbd
    have hfin1 : ((S ∩ (G : Set E)).ncard : ENNReal) * μ F ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hFfin
    have h2 : (((S ∩ (G : Set E)).ncard : ENNReal) * μ F).toReal ≤ μ.real (S + F) :=
      (ENNReal.toReal_le_toReal hfin1 hSFfin).mpr h
    simpa [measureReal_def] using h2
  -- lower real bound
  have hloR : μ.real (latticeErosion S F) ≤ ((S ∩ (G : Set E)).ncard : ℝ) * μ.real F := by
    have h := measure_latticeErosion_le_ncard_mul fund hSbd
    have hfin2 : ((S ∩ (G : Set E)).ncard : ENNReal) * μ F ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hFfin
    have h2 : μ.real (latticeErosion S F)
        ≤ (((S ∩ (G : Set E)).ncard : ENNReal) * μ F).toReal :=
      (ENNReal.toReal_le_toReal hEfin hfin2).mpr h
    simpa [measureReal_def] using h2
  -- thickening bounds
  have hthick1 : μ.real (S + F) ≤ μ.real S + μ.real (frontier S + (F - F)) := by
    have hENN : μ (S + F) ≤ μ S + μ (frontier S + (F - F)) :=
      le_trans (measure_mono (add_subset_self_union_frontier_add_sub hF h0F))
        (measure_union_le _ _)
    calc μ.real (S + F) = (μ (S + F)).toReal := by rw [measureReal_def]
      _ ≤ (μ S + μ (frontier S + (F - F))).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSfin, hTfin⟩) hENN
      _ = μ.real S + μ.real (frontier S + (F - F)) := by
          rw [ENNReal.toReal_add hSfin hTfin, measureReal_def, measureReal_def]
  have hthick2 : μ.real S ≤ μ.real (latticeErosion S F) + μ.real (frontier S + (F - F)) := by
    have hENN : μ S ≤ μ (latticeErosion S F) + μ (frontier S + (F - F)) :=
      le_trans (measure_mono (subset_latticeErosion_union_frontier_add_sub hF h0F))
        (measure_union_le _ _)
    calc μ.real S = (μ S).toReal := by rw [measureReal_def]
      _ ≤ (μ (latticeErosion S F) + μ (frontier S + (F - F))).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hEfin, hTfin⟩) hENN
      _ = μ.real (latticeErosion S F) + μ.real (frontier S + (F - F)) := by
          rw [ENNReal.toReal_add hEfin hTfin, measureReal_def, measureReal_def]
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := frontier S + (F - F))]

/-- Scaled corollary: the sandwich applied to `t • S` (e.g. `t = s^{1/d}`
for a homogeneous region; no homogeneity hypothesis is needed for this
statement itself). -/
theorem abs_ncard_smul_mul_measureReal_sub_le (fund : IsAddFundamentalDomain G F μ)
    (hF : Convex ℝ F) (h0F : (0 : E) ∈ F) (hFbd : Bornology.IsBounded F)
    {t : ℝ} (ht : Bornology.IsBounded (t • S)) :
    |(((t • S) ∩ (G : Set E)).ncard : ℝ) * μ.real F - μ.real (t • S)|
      ≤ μ.real (frontier (t • S) + (F - F)) :=
  abs_ncard_mul_measureReal_sub_le (S := t • S) fund hF h0F hFbd ht

section ZLatticeSpec

variable {ι : Type*} [Fintype ι] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  (b : Module.Basis ι ℤ L)

/-- The fundamental parallelepiped `{m | ∀ i, b.repr m i ∈ Ico 0 1}` is convex. -/
theorem convex_fundamentalDomain {ι' : Type*} (b₀ : Module.Basis ι' ℝ E) :
    Convex ℝ (ZSpan.fundamentalDomain b₀) := by
  intro x hx y hy a c ha hc hab
  rw [ZSpan.mem_fundamentalDomain] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  have he : b₀.repr (a • x + c • y) i = a * (b₀.repr x i) + c * (b₀.repr y i) := by
    simp [map_add, map_smul]
  rw [he]
  refine ⟨add_nonneg (mul_nonneg ha hxi.1) (mul_nonneg hc hyi.1), ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hyi.2
  · by_cases hc0 : c = 0
    · subst hc0
      simp only [zero_mul, add_zero] at hab ⊢
      rw [hab, one_mul]
      exact hxi.2
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hlt := add_lt_add (mul_lt_mul_of_pos_left hxi.2 ha')
        (mul_lt_mul_of_pos_left hyi.2 hc')
      linarith

/-- `0` lies in every fundamental parallelepiped. -/
theorem zero_mem_fundamentalDomain {ι' : Type*} (b₀ : Module.Basis ι' ℝ E) :
    (0 : E) ∈ ZSpan.fundamentalDomain b₀ := by
  simp [ZSpan.mem_fundamentalDomain]

/-- **ZLattice upper bound.** `card (S ∩ L) · μ F₀ ≤ μ (S + F₀)` where
`F₀` is the fundamental parallelepiped of an integral basis of `L`. -/
theorem zlat_ncard_mul_measure_le_measure_add (hSbd : Bornology.IsBounded S) :
    ((S ∩ (L : Set E)).ncard : ENNReal)
      * μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L))
      ≤ μ (S + ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) := by
  haveI : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have fund0 : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) μ :=
    ZLattice.isAddFundamentalDomain b μ
  have h := ncard_mul_measure_le_measure_add (G := L.toAddSubgroup)
    (F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) (S := S) fund0 hSbd
  simpa only [Submodule.coe_toAddSubgroup] using h

/-- **ZLattice lower bound.** `μ (erosion S F₀) ≤ card (S ∩ L) · μ F₀`. -/
theorem zlat_measure_latticeErosion_le_ncard_mul (hSbd : Bornology.IsBounded S) :
    μ (latticeErosion S (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)))
      ≤ ((S ∩ (L : Set E)).ncard : ENNReal)
        * μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) := by
  haveI : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have fund0 : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) μ :=
    ZLattice.isAddFundamentalDomain b μ
  have h := measure_latticeErosion_le_ncard_mul (G := L.toAddSubgroup)
    (F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) (S := S) fund0 hSbd
  simpa only [Submodule.coe_toAddSubgroup] using h

/-- **ZLattice quantitative sandwich (headline).**
`|card (S ∩ L) · covolume L μ - μ.real S| ≤ μ.real (frontier S + (F₀ - F₀))`. -/
theorem zlat_abs_ncard_mul_covolume_sub_le (hSbd : Bornology.IsBounded S) :
    |((S ∩ (L : Set E)).ncard : ℝ) * ZLattice.covolume L μ - μ.real S|
      ≤ μ.real (frontier S
        + (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
          - ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L))) := by
  haveI : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have fund0 : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) μ :=
    ZLattice.isAddFundamentalDomain b μ
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ
    (ZLattice.isAddFundamentalDomain b μ)]
  have h := abs_ncard_mul_measureReal_sub_le (G := L.toAddSubgroup)
    (F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) (S := S) fund0
    (convex_fundamentalDomain _) (zero_mem_fundamentalDomain _)
    (ZSpan.fundamentalDomain_isBounded _) hSbd
  simpa only [Submodule.coe_toAddSubgroup] using h

/-- Scaled ZLattice headline: the sandwich applied to `t • S`. -/
theorem zlat_abs_ncard_smul_mul_covolume_sub_le {t : ℝ} (ht : Bornology.IsBounded (t • S)) :
    |(((t • S) ∩ (L : Set E)).ncard : ℝ) * ZLattice.covolume L μ - μ.real (t • S)|
      ≤ μ.real (frontier (t • S)
        + (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
          - ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L))) := by
  haveI : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have fund0 : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) μ :=
    ZLattice.isAddFundamentalDomain b μ
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ
    (ZLattice.isAddFundamentalDomain b μ)]
  have h := abs_ncard_smul_mul_measureReal_sub_le (G := L.toAddSubgroup)
    (F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) (S := S) fund0
    (convex_fundamentalDomain _) (zero_mem_fundamentalDomain _)
    (ZSpan.fundamentalDomain_isBounded _) ht
  simpa only [Submodule.coe_toAddSubgroup] using h

end ZLatticeSpec

end

end ProofGen.Erdos479.Phase88
