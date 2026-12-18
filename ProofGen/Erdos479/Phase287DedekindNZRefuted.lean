module

public import ProofGen.Erdos479.Phase223SmallTranche
public import ProofGen.Erdos479.Phase249OrbitCheap

/-!
# Phase 287: the named package `DedekindNZ223` is false at `k = 1`

## The defect

`DedekindNZ223 k hk` (`Phase223SmallTranche.lean:204`) asserts, per prime
level `3 ≤ ℓ ≤ (log X)^{1/4}` and for large `X`, both

* `|N₄ − A₄/ℓ| ≤ C·X/((log X)²·√ℓ·(log X)^{1/8})` for `M4 ℓ k`, and
* `|N_k − A_k/(2ℓ)| ≤ C·X/((log X)²·√ℓ·(log X)^{1/8})` for `Mk ℓ k`,

where `N_k = #(splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k)` and
`A_k = #(apFinset169 X ℓ (Ek' ℓ k))`.

The `Mk` main term `A_k/(2ℓ)` is the Chebotarev main term only when the
Kummer step `[Mk ℓ k : Fcyc 1 ℓ k]` equals `2ℓ` (the full degree of
`x^{2ℓ} = k`).  At `k = 1` the generator is a root of `x^{2ℓ} − 1`, so this
never happens: for every prime `ℓ`, every `p` in the AP finset satisfies
`(1 : ZMod p)^{(p−1)/(2ℓ)} = 1`, hence (Phase 169)
`splitPrimesLe (Mk ℓ 1) X \ Ek' ℓ 1 = apFinset169 X ℓ (Ek' ℓ 1)` and the
`Mk` deviation is *exactly* `(1 − 1/(2ℓ))·A_k`, i.e. `5A/6` at `ℓ = 3`.

Since the AP count is `≫ X/log X` (Phase 249 lower bound at `ℓ = 3`,
`Ek' 3 1`), this deviation is far larger than the claimed
`X/((log X)^{17/8})` bound: `DedekindNZ223 1` is false.  Consequently the
derived named package `SmallTranche221 1` is false as well (a single level
`ℓ = 3` already contributes `≫ X/log X`, exceeding `C·X/(log X)²`).

## Scope

Downstream terminal masters use `Even k` (`A_infinite_of_...`), so the
`k = 1` refutation documents a real defect of the package *as stated*
(the `Mk` main term is not the correct Chebotarev term for non-maximal
Kummer steps) without by itself breaking the even-`k` route.  The same
mechanism does **not** refute `DedekindNZ223 (−1)` with the tools in tree:
for `k = −1` the filter is `(−1)^{(p−1)/6} = 1`, and cutting the AP count in
half requires a lower bound for the sub-AP `p ≡ 1 (mod 12)`, which is not
available here; only the full AP lower bound (Phase 249) is proved.

## Results

* `mk_sdiff_card_one287`: the `Mk` split count at `k = 1` equals the AP
  count (for `ℓ = 3`).
* `dev_Mk_one287`: the `Mk` deviation at `k = 1`, `ℓ = 3` is `5A/6`.
* `not_dedekindNZ223_one`: `¬ DedekindNZ223 1 _`.
* `not_smallTranche221_one`: `¬ SmallTranche221 1`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## The `Mk` split count at `k = 1` equals the AP count -/

/-- At `k = 1`, `ℓ = 3`, the Kummer filter is `(1 : ZMod p)^{(p-1)/6} = 1`,
i.e. identically true: the split count equals the AP count. -/
theorem mk_sdiff_card_one287 (X : ℕ) :
    (splitPrimesLe (Mk 3 1) X \ Ek' 3 1).card =
      (apFinset169 X 3 (Ek' 3 1)).card := by
  rw [splitPrimesLe_Mk_sdiff_eq169 (ℓ := 3) (k := 1) (by norm_num) (by norm_num) X]
  congr 1
  exact Finset.filter_true_of_mem (fun p _ => by simp)

/-- At `k = 1`, `ℓ = 3`, the `Mk` deviation is `|A − A/6| = 5A/6`. -/
theorem dev_Mk_one287 (X : ℕ) :
    |(((splitPrimesLe (Mk 3 1) X \ Ek' 3 1).card : ℝ)) -
        ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) / (2 * ((3 : ℕ) : ℝ))| =
      5 * ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) / 6 := by
  have hcard := mk_sdiff_card_one287 X
  have hA : (0 : ℝ) ≤ ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) := Nat.cast_nonneg _
  rw [hcard]
  have hden : (2 * ((3 : ℕ) : ℝ)) = 6 := by push_cast; norm_num
  rw [hden, abs_of_nonneg (by linarith), show (6 : ℝ) = 2 * 3 by norm_num]
  ring

/-! ## Elementary choices of a large `X` -/

/-- For every real threshold `T` and naturals `X₀, X₁` there is `X` with
`log X > T`, `X ≥ X₀`, `X ≥ X₁`. -/
theorem exists_X_log_gt287 (T : ℝ) (X₀ X₁ : ℕ) :
    ∃ X : ℕ, T < Real.log (X : ℝ) ∧ X₀ ≤ X ∧ X₁ ≤ X := by
  obtain ⟨X, hX⟩ := exists_nat_gt (max (Real.exp T) (max (X₀ : ℝ) (X₁ : ℝ)))
  have hexp : Real.exp T < (X : ℝ) := (le_max_left _ _).trans_lt hX
  have hX0 : (X₀ : ℝ) ≤ (X : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hX.le
  have hX1 : (X₁ : ℝ) ≤ (X : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hX.le
  refine ⟨X, ?_, by exact_mod_cast hX0, by exact_mod_cast hX1⟩
  have := Real.log_lt_log (Real.exp_pos T) hexp
  rwa [Real.log_exp] at this

/-- `3 < L^{1/4}` for `L > 81` (since `3⁴ = 81`). -/
theorem three_lt_rpow_one_div_four287 {L : ℝ} (h : 81 < L) :
    (3 : ℝ) < L ^ ((1 : ℝ) / 4) := by
  have hL : (0 : ℝ) ≤ L := by linarith
  rw [show (1 : ℝ) / 4 = (4 : ℝ)⁻¹ by norm_num]
  refine (Real.lt_rpow_inv_iff_of_pos (by norm_num) hL (by norm_num)).mpr ?_
  have h81 : (3 : ℝ) ^ (4 : ℝ) = 81 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rwa [h81]

/-! ## `DedekindNZ223` is false at `k = 1` -/

/-- **`DedekindNZ223` fails at `k = 1`.**  At `ℓ = 3` the `Mk` deviation is
`5A/6` with `A ≫ X/log X`, while the package claims
`≤ C·X/((log X)^{17/8}·√3)`. -/
theorem not_dedekindNZ223_one : ¬ DedekindNZ223 (1 : ℤ) (by norm_num) := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨X₁, hX₁⟩ := apFinset169_three_Ek_sixth_card_lower249 (t := 1) (by norm_num)
  have hA0pos : (0 : ℝ) < (49 / 240 : ℝ) * Real.sqrt 3 := by positivity
  obtain ⟨X, hTL, hX03, hX1⟩ := exists_X_log_gt287
    (max 81 (max 1 (C / ((49 / 240 : ℝ) * Real.sqrt 3) + 1))) (max X₀ 3) X₁
  have hX0 : X₀ ≤ X := (le_max_left _ _).trans hX03
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX03
  let L : ℝ := Real.log (X : ℝ)
  have hL81 : (81 : ℝ) < L := lt_of_le_of_lt (le_max_left _ _) hTL
  have hL1 : (1 : ℝ) < L :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hTL
  have hLpos : (0 : ℝ) < L := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  have hLC : C < ((49 / 240 : ℝ) * Real.sqrt 3) * L := by
    have hT : C / ((49 / 240 : ℝ) * Real.sqrt 3) + 1 < L :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hTL
    have hCA : C / ((49 / 240 : ℝ) * Real.sqrt 3) < L := by linarith
    have hmul := mul_lt_mul_of_pos_left hCA hA0pos
    rwa [mul_div_cancel₀ C hA0pos.ne'] at hmul
  have h3lt : (3 : ℝ) < L ^ ((1 : ℝ) / 4) := three_lt_rpow_one_div_four287 hL81
  have hMk := (hb X hX0 3 (by norm_num) (by norm_num) (le_of_lt h3lt)).2
  have hA : (49 / 200 : ℝ) * (X : ℝ) / L ≤
      ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) := by
    have := hX₁ X hX1
    simpa [L] using this
  have hDpos : (0 : ℝ) < L ^ 2 * Real.sqrt 3 * L ^ ((1 : ℝ) / 8) := by
    have hL2 : (0 : ℝ) < L ^ 2 := pow_pos hLpos 2
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hL8 : (0 : ℝ) < L ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hLpos _
    exact mul_pos (mul_pos hL2 hs3) hL8
  have h5 : 5 * ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) / 6 ≤
      C * (X : ℝ) / (L ^ 2 * Real.sqrt 3 * L ^ ((1 : ℝ) / 8)) := by
    rw [← dev_Mk_one287 X]
    exact hMk
  have hlow : (49 / 240 : ℝ) * (X : ℝ) / L ≤
      C * (X : ℝ) / (L ^ 2 * Real.sqrt 3 * L ^ ((1 : ℝ) / 8)) := by
    calc (49 / 240 : ℝ) * (X : ℝ) / L
        = 5 / 6 * ((49 / 200 : ℝ) * (X : ℝ) / L) := by ring
      _ ≤ 5 / 6 * ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hA (by norm_num)
      _ = 5 * ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) / 6 := by ring
      _ ≤ _ := h5
  have hkey : (49 / 240 : ℝ) * Real.sqrt 3 * L ^ ((9 : ℝ) / 8) ≤ C := by
    have hmul : ((49 / 240 : ℝ) * (X : ℝ) / L) *
        (L ^ 2 * Real.sqrt 3 * L ^ ((1 : ℝ) / 8)) ≤ C * (X : ℝ) :=
      (le_div_iff₀ hDpos).mp hlow
    have hdiv : ((49 / 240 : ℝ) * (X : ℝ) / L) *
        (L ^ 2 * Real.sqrt 3 * L ^ ((1 : ℝ) / 8)) / (X : ℝ) ≤ C :=
      (div_le_iff₀ hXpos).mpr hmul
    have heq : ((49 / 240 : ℝ) * (X : ℝ) / L) *
        (L ^ 2 * Real.sqrt 3 * L ^ ((1 : ℝ) / 8)) / (X : ℝ) =
        (49 / 240 : ℝ) * Real.sqrt 3 * L ^ ((9 : ℝ) / 8) := by
      have hL9 : L ^ ((9 : ℝ) / 8) = L * L ^ ((1 : ℝ) / 8) := by
        rw [show (9 : ℝ) / 8 = 1 + 1 / 8 by norm_num, Real.rpow_add hLpos,
          Real.rpow_one]
      rw [hL9]
      field_simp
    rwa [heq] at hdiv
  have hL9le : L ≤ L ^ ((9 : ℝ) / 8) := by
    have := Real.rpow_le_rpow_of_exponent_le (le_of_lt hL1)
      (show (1 : ℝ) ≤ 9 / 8 by norm_num)
    rwa [Real.rpow_one] at this
  have hle : ((49 / 240 : ℝ) * Real.sqrt 3) * L ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left hL9le hA0pos.le) hkey
  linarith [hLC, hle]

/-! ## `SmallTranche221` is false at `k = 1` -/

/-- **`SmallTranche221` fails at `k = 1`.**  At `ℓ = 3` (in the small range
for large `X`) the deviation is `5A/6 ≫ X/log X`, while the package claims
the whole small-range sum is `≤ C·X/(log X)²`. -/
theorem not_smallTranche221_one : ¬ SmallTranche221 (1 : ℤ) := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨X₁, hX₁⟩ := apFinset169_three_Ek_sixth_card_lower249 (t := 1) (by norm_num)
  have hA1pos : (0 : ℝ) < (49 / 240 : ℝ) := by norm_num
  obtain ⟨X, hTL, hX03, hX1⟩ := exists_X_log_gt287
    (max 81 (max 1 (C / (49 / 240 : ℝ) + 1))) (max X₀ 3) X₁
  have hX0 : X₀ ≤ X := (le_max_left _ _).trans hX03
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX03
  let L : ℝ := Real.log (X : ℝ)
  have hL81 : (81 : ℝ) < L := lt_of_le_of_lt (le_max_left _ _) hTL
  have hLpos : (0 : ℝ) < L := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  have hLC : C < (49 / 240 : ℝ) * L := by
    have hT : C / (49 / 240 : ℝ) + 1 < L :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hTL
    have hCA : C / (49 / 240 : ℝ) < L := by linarith
    have hmul := mul_lt_mul_of_pos_left hCA hA1pos
    rwa [mul_div_cancel₀ C hA1pos.ne'] at hmul
  have h3lt : (3 : ℝ) < L ^ ((1 : ℝ) / 4) := three_lt_rpow_one_div_four287 hL81
  have h3mem : 3 ∈ smallRange221 X := by
    rw [mem_smallRange221]
    refine ⟨?_, h3lt⟩
    rw [mem_levelRange169]
    refine ⟨by norm_num, hX3, by norm_num, ?_⟩
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
      rw [h1]
      exact Real.sqrt_le_sqrt (by exact_mod_cast le_trans (by norm_num : 1 ≤ 3) hX3)
    have hlog3 : (3 : ℝ) ≤ L := by linarith
    calc (3 : ℝ) = 1 * 3 := by norm_num
      _ ≤ Real.sqrt (X : ℝ) * L :=
          mul_le_mul hsqrt1 hlog3 (by norm_num) (Real.sqrt_nonneg _)
  have hsingle := Finset.single_le_sum (s := smallRange221 X)
    (f := fun ℓ => kummerSignedDev220 X ℓ 1)
    (fun ℓ _ => kummerSignedDev220_nonneg221 X ℓ 1) h3mem
  have hsum := hb X hX0
  have hA : (49 / 200 : ℝ) * (X : ℝ) / L ≤
      ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) := by
    have := hX₁ X hX1
    simpa [L] using this
  have hdev : (49 / 240 : ℝ) * (X : ℝ) / L ≤ kummerSignedDev220 X 3 1 := by
    have h5 : 5 * ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) / 6 ≤
        kummerSignedDev220 X 3 1 := by
      unfold kummerSignedDev220
      rw [dev_Mk_one287 X]
      have h0 : (0 : ℝ) ≤
          |(((splitPrimesLe (M4 3 1) X \ E4' 3 1).card : ℝ)) -
            ((apFinset169 X 3 (E4' 3 1)).card : ℝ) / (3 : ℝ)| := abs_nonneg _
      linarith
    calc (49 / 240 : ℝ) * (X : ℝ) / L
        = 5 / 6 * ((49 / 200 : ℝ) * (X : ℝ) / L) := by ring
      _ ≤ 5 / 6 * ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hA (by norm_num)
      _ = 5 * ((apFinset169 X 3 (Ek' 3 1)).card : ℝ) / 6 := by ring
      _ ≤ _ := h5
  have hkey : (49 / 240 : ℝ) * L ≤ C := by
    have h1 : (49 / 240 : ℝ) * (X : ℝ) / L ≤ C * (X : ℝ) / L ^ 2 :=
      le_trans hdev (le_trans hsingle hsum)
    have h2 : ((49 / 240 : ℝ) * (X : ℝ) / L) * L ^ 2 ≤ C * (X : ℝ) :=
      (le_div_iff₀ (pow_pos hLpos 2)).mp h1
    have h3 : ((49 / 240 : ℝ) * L) * (X : ℝ) ≤ C * (X : ℝ) := by
      have heq : ((49 / 240 : ℝ) * (X : ℝ) / L) * L ^ 2 =
          ((49 / 240 : ℝ) * L) * (X : ℝ) := by
        field_simp
      rwa [heq] at h2
    exact le_of_mul_le_mul_right h3 hXpos
  linarith [hLC, hkey]

end ProofGen.Erdos479
