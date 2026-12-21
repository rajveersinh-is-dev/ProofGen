A109905 Lean 4 blueprint (Mathlib v4.36.0). Not compiled in this session; no tools used.

```lean
import Mathlib
```

**1. `conic_mod_prime_card`**

```lean
theorem conic_mod_prime_card (q : ℕ) [Fact q.Prime] (hq : 2 < q)
    (c : ZMod q) (hc : c ≠ 0) :
    ((Finset.univ : Finset (ZMod q × ZMod q)).filter
      (fun p => p.1 ^ 2 - p.2 ^ 2 = c)).card = q - 1 := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have hA : ((Finset.univ : Finset (ZMod q × ZMod q)).filter
      (fun p => p.1 ^ 2 - p.2 ^ 2 = c)).card =
      ((Finset.univ : Finset (ZMod q × ZMod q)).filter
        (fun p => p.1 * p.2 = c)).card := by
    refine Finset.card_bij (fun p _ => (p.1 - p.2, p.1 + p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← hp]; ring
    · intro p hp r hr h
      simp only [Prod.mk.injEq] at h
      ext
      · have : (2 : ZMod q) * p.1 = (2 : ZMod q) * r.1 := by
          linear_combination h.1 + h.2
        exact mul_left_cancel₀ h2 this
      · have : (2 : ZMod q) * p.2 = (2 : ZMod q) * r.2 := by
          linear_combination h.2 - h.1
        exact mul_left_cancel₀ h2 this
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨((p.1 + p.2) * (2 : ZMod q)⁻¹,
        (p.2 - p.1) * (2 : ZMod q)⁻¹), ?_, ?_⟩
      · have hxy :
          (((p.1 + p.2) * (2 : ZMod q)⁻¹ - (p.2 - p.1) * (2 : ZMod q)⁻¹) *
           ((p.1 + p.2) * (2 : ZMod q)⁻¹ + (p.2 - p.1) * (2 : ZMod q)⁻¹))
            = p.1 * p.2 := by
          field_simp [h2]; ring
        rw [← hp, ← hxy]; ring
      · ext <;> field_simp [h2] <;> ring
  rw [hA]
  have hB : ((Finset.univ : Finset (ZMod q × ZMod q)).filter
      (fun p => p.1 * p.2 = c)).card =
      ((Finset.univ : Finset (ZMod q)).filter (fun u => u ≠ 0)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro h0
      exact hc (by rw [← hp, h0, zero_mul])
    · intro p hp r hr h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hr h
      have h0 : p.1 ≠ 0 := by
        intro h0; exact hc (by rw [← hp, h0, zero_mul])
      have : p.1 * p.2 = p.1 * r.2 := by rw [hp, h, hr]
      have h2' := mul_left_cancel₀ h0 this
      ext
      · exact h
      · exact h2'
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine ⟨(u, c * u⁻¹), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      calc
        u * (c * u⁻¹) = c * (u * u⁻¹) := by ring
        _ = c := by rw [mul_inv_cancel₀ hu, mul_one]
  rw [hB]
  have hset : (Finset.univ.filter (fun u : ZMod q => u ≠ 0)) =
      (Finset.univ.erase 0) := by
    ext u; simp [Finset.mem_erase, Ne.comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card]
```

**2. `inv_one_sub_le_exp_two_mul`**

```lean
theorem inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x); linarith
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have hle : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    calc
      (1 - x)⁻¹ = (1 - x)⁻¹ * 1 := by ring
      _ ≤ (1 - x)⁻¹ * ((1 - x) * (1 + 2 * x)) :=
        mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hpos.le)
      _ = 1 + 2 * x := by field_simp [hpos.ne']
  exact hle.trans hexp
```

**3. `survivors_ge_div_of_window_cover`**

```lean
theorem survivors_ge_div_of_window_cover (N W : ℕ) (hW : 0 < W)
    (hit : ℕ → Prop)
    (hcover : ∀ a, ∃ k ∈ Finset.Icc (a + 1) (a + W), ¬ hit k) :
    (N / 2) / W ≤
      ((Finset.Icc 1 (N / 2)).filter (fun k => ¬ hit k)).card := by
  classical
  let k : ℕ → ℕ := fun j => Classical.choose (hcover (j * W))
  have hk : ∀ j, k j ∈ Finset.Icc (j * W + 1) (j * W + W) ∧ ¬ hit (k j) :=
    fun j => Classical.choose_spec (hcover (j * W))
  let S := Finset.range ((N / 2) / W)
  have hmem : ∀ j ∈ S,
      k j ∈ (Finset.Icc 1 (N / 2)).filter (fun k => ¬ hit k) := by
    intro j hj
    simp only [S, Finset.mem_range] at hj
    obtain ⟨hkI, hnh⟩ := hk j
    simp only [Finset.mem_filter, Finset.mem_Icc] at hkI ⊢
    refine ⟨⟨by omega, ?_⟩, hnh⟩
    have h1 : j + 1 ≤ (N / 2) / W := Nat.succ_le_of_lt hj
    calc
      k j ≤ j * W + W := hkI.2
      _ = (j + 1) * W := by ring
      _ ≤ (N / 2) / W * W := Nat.mul_le_mul_right W h1
      _ ≤ N / 2 := Nat.div_mul_le_self _ _
  have hinj : Function.Injective k := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (i + 1) * W ≤ j * W :=
        Nat.mul_le_mul_right W (by omega)
      have hi := (hk i).1; have hj := (hk j).1
      simp only [Finset.mem_Icc] at hi hj; omega
    · have h1 : (j + 1) * W ≤ i * W :=
        Nat.mul_le_mul_right W (by omega)
      have hi := (hk i).1; have hj := (hk j).1
      simp only [Finset.mem_Icc] at hi hj; omega
  have hsub : S.image k ⊆
      (Finset.Icc 1 (N / 2)).filter (fun k => ¬ hit k) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact hmem j hj
  have hcard : (S.image k).card = S.card :=
    Finset.card_image_of_injective S hinj
  have := Finset.card_le_card hsub
  rw [hcard] at this
  simpa [S] using this
```

**4. `chi4_partial_sum_pos` and `chi8_partial_sum_pos`**

```lean
theorem chi4_partial_sum_pos (s : ℝ) (m : ℕ)
    (chi4_pair_pos : ∀ k : ℕ,
      0 < ((4 * k + 1 : ℕ) : ℝ) ^ (-s) -
          ((4 * k + 3 : ℕ) : ℝ) ^ (-s))
    (_hs : 0 < s) (hm : 0 < m) :
    0 < ∑ k ∈ Finset.range m,
      (((4 * k + 1 : ℕ) : ℝ) ^ (-s) -
       ((4 * k + 3 : ℕ) : ℝ) ^ (-s)) :=
  Finset.sum_pos (fun k _ => chi4_pair_pos k)
    ⟨0, Finset.mem_range.mpr hm⟩

theorem chi8_partial_sum_pos (s : ℝ) (m : ℕ)
    (chi8_quad_pos : ∀ k : ℕ,
      0 < (((8 * k + 1 : ℕ) : ℝ) ^ (-s) -
            ((8 * k + 3 : ℕ) : ℝ) ^ (-s)) +
          (((8 * k + 5 : ℕ) : ℝ) ^ (-s) -
            ((8 * k + 7 : ℕ) : ℝ) ^ (-s)))
    (_hs : 0 < s) (hm : 0 < m) :
    0 < ∑ k ∈ Finset.range m,
      ((((8 * k + 1 : ℕ) : ℝ) ^ (-s) -
         ((8 * k + 3 : ℕ) : ℝ) ^ (-s)) +
       (((8 * k + 5 : ℕ) : ℝ) ^ (-s) -
         ((8 * k + 7 : ℕ) : ℝ) ^ (-s))) :=
  Finset.sum_pos (fun k _ => chi8_quad_pos k)
    ⟨0, Finset.mem_range.mpr hm⟩
```

Summary:
- A109905 conic count reduces to a product set, then to nonzero residues.
- The exponential bound is the product inequality plus `Real.add_one_le_exp`.
- Window covering gives disjoint survivor blocks; both chi sums are positive by grouping.