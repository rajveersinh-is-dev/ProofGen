import ProofGen.MO512339.Defs

/-!
# Connection to the Unfair 0–1 Polynomial Conjecture

We formalize the exact polynomial equivalence noted in MathOverflow Question 512339:
1. `defect v = 0` iff `v` is a nonnegative scalar multiple of a `0`–`1` vector (`isBinaryMultiple`).
2. `toPoly (conv x y) = toPoly x * toPoly y` in `ℝ[X]`.
3. If `C * defect x * defect y ≤ defect (conv x y)` holds with `C > 0` and `conv x y` is a
   `0`–`1` polynomial with `x, y` monic and nonnegative, then **both** `x` and `y` are
   `0`–`1` polynomials (Veronica Phan's reduction from MO 512339).
4. Note also the converse for a single binary factor: if `x` is a monic `0`–`1` vector,
   `y ≥ 0`, and `conv x y` is a `0`–`1` vector, then `y` is a `0`–`1` vector.
-/

open Finset BigOperators Polynomial

namespace ProofGen.MO512339

/-- A vector `v` is a scalar multiple of a `0`–`1` vector. -/
def isBinaryMultiple {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ i : Fin m, v i = 0 ∨ v i = c

/-- A vector `v` is a `0`–`1` (binary) vector. -/
def isBinary {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, v i = 0 ∨ v i = 1

/-- Convert a finite vector `v : Fin m → ℝ` to a polynomial `∑ v_k X^k ∈ ℝ[X]`. -/
noncomputable def toPoly {m : ℕ} (v : Fin m → ℝ) : ℝ[X] :=
  ∑ k : Fin m, Polynomial.monomial k.val (v k)

/-- Exact characterization of the zero locus of `defect` on the nonnegative orthant. -/
theorem defect_eq_zero_iff_isBinaryMultiple {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) :
    defect v = 0 ↔ isBinaryMultiple v := by
  rw [defect_eq_zero_iff hv]
  constructor
  · intro hall
    by_cases hex : ∃ i : Fin m, 0 < v i
    · obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨v i₀, le_of_lt hi₀, fun j => ?_⟩
      rcases eq_or_lt_of_le (hv j) with hj | hj
      · left; exact hj.symm
      · right; exact hall j i₀ hj hi₀
    · push Not at hex
      refine ⟨0, le_rfl, fun j => Or.inl (le_antisymm (hex j) (hv j))⟩
  · rintro ⟨c, _, hc⟩ i j hi hj
    have hci : v i = c := (hc i).resolve_left (ne_of_gt hi)
    have hcj : v j = c := (hc j).resolve_left (ne_of_gt hj)
    rw [hci, hcj]

/-- Coefficient formula for `toPoly v`. -/
theorem coeff_toPoly {m : ℕ} (v : Fin m → ℝ) (k : ℕ) :
    (toPoly v).coeff k = if h : k < m then v ⟨k, h⟩ else 0 := by
  unfold toPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [hk]
    · intro i _ hi
      have : i.val ≠ k := fun heq => hi (Fin.ext heq)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : i.val ≠ k := by omega
    simp [this]

/-- Convolution corresponds exactly to polynomial multiplication in `ℝ[X]`. -/
theorem toPoly_conv {n m : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin (m + 1) → ℝ) :
    toPoly (conv x y) = toPoly x * toPoly y := by
  unfold toPoly
  rw [Finset.sum_mul_sum]
  simp_rw [Polynomial.monomial_mul_monomial]
  calc ∑ k : Fin (n + m + 1), Polynomial.monomial k.val (conv x y k)
      = ∑ k : Fin (n + m + 1), ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          if i.val + j.val = k.val then Polynomial.monomial k.val (x i * y j) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold conv
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
    _ = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), ∑ k : Fin (n + m + 1),
          if i.val + j.val = k.val then Polynomial.monomial k.val (x i * y j) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), Polynomial.monomial (i.val + j.val) (x i * y j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hlt : i.val + j.val < n + m + 1 := by omega
        rw [Finset.sum_eq_single ⟨i.val + j.val, hlt⟩]
        · simp
        · intro k _ hk
          have hne : i.val + j.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- If `x` is a binary vector with `x 0 = 1` (or any nonzero entry), `y ≥ 0`, and `conv x y`
is a binary vector, then `y` is also a binary vector (the elementary step in MO 512339). -/
theorem isBinary_of_isBinary_conv_left {n m : ℕ}
    {x : Fin (n + 1) → ℝ} {y : Fin (m + 1) → ℝ}
    (hx_bin : isBinary x) (hy_nn : ∀ j, 0 ≤ y j) (hz_bin : isBinary (conv x y))
    (hx_nz : ∃ i, x i = 1) :
    isBinary y := by
  -- Pick the largest index i₀ with x i₀ = 1; prove y j ∈ {0, 1} by downward induction on j.
  let S := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => x i = 1)
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hx_nz
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i₀ := S.max' hS_ne
  have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hS_ne
  have hi₀_one : x i₀ = 1 := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_max : ∀ i : Fin (n + 1), i₀ < i → x i = 0 := by
    intro i hlt
    rcases hx_bin i with h0 | h1
    · exact h0
    · exfalso
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      exact not_lt_of_ge (Finset.le_max' S i hmem) hlt
  have haux : ∀ d : ℕ, ∀ j : Fin (m + 1), m - j.val = d → y j = 0 ∨ y j = 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hj_eq
      have hlt : i₀.val + j.val < n + m + 1 := by omega
      have hconv_val : conv x y ⟨i₀.val + j.val, hlt⟩ =
          y j + ∑ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1))).filter
            (fun p => p.1.val + p.2.val = i₀.val + j.val ∧ p.1 ≠ i₀), x p.1 * y p.2 := by
        unfold conv
        rw [← Finset.sum_product', Finset.univ_product_univ]
        have hfilt : (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1))).sum
            (fun p => if p.1.val + p.2.val = i₀.val + j.val then x p.1 * y p.2 else 0) =
            ∑ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1))).filter
              (fun p => p.1.val + p.2.val = i₀.val + j.val), x p.1 * y p.2 := by
          simp [Finset.sum_filter]
        dsimp only
        rw [hfilt]
        have hmem0 : (i₀, j) ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1))).filter
            (fun p => p.1.val + p.2.val = i₀.val + j.val) := by
          simp
        rw [← Finset.add_sum_erase _ _ hmem0]
        congr 1
        · rw [hi₀_one, one_mul]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext p
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, hsum⟩
            refine ⟨hsum, fun heq => hne (Prod.ext heq (Fin.ext ?_))⟩
            have h1 : p.1.val = i₀.val := congr_arg Fin.val heq
            dsimp only
            omega
          · rintro ⟨hsum, hne⟩
            exact ⟨fun heq => hne (congr_arg Prod.fst heq), hsum⟩
      set rest := ∑ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1))).filter
          (fun p => p.1.val + p.2.val = i₀.val + j.val ∧ p.1 ≠ i₀), x p.1 * y p.2
      have hterm_bin : ∀ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1))).filter
          (fun p => p.1.val + p.2.val = i₀.val + j.val ∧ p.1 ≠ i₀),
          x p.1 * y p.2 = 0 ∨ x p.1 * y p.2 = 1 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases lt_or_gt_of_ne hp.2 with hlt_p | hgt_p
        · have hgt_j : j.val < p.2.val := by omega
          have hd_lt : m - p.2.val < d := by omega
          rcases ih (m - p.2.val) hd_lt p.2 rfl with hy0 | hy1
          · left; simp [hy0]
          · rcases hx_bin p.1 with hx0 | hx1
            · left; simp [hx0]
            · right; simp [hx1, hy1]
        · left; simp [hi₀_max p.1 hgt_p]
      have hrest_nat : ∃ t : ℕ, rest = (t : ℝ) := by
        have hsum_nat : ∀ (A : Finset (Fin (n + 1) × Fin (m + 1))) (f : _ → ℝ),
            (∀ p ∈ A, f p = 0 ∨ f p = 1) → ∃ t : ℕ, ∑ p ∈ A, f p = (t : ℝ) := by
          intro A f hf
          classical
          induction A using Finset.induction with
          | empty => exact ⟨0, by simp⟩
          | insert a s ha ihs =>
            obtain ⟨t, ht⟩ := ihs (fun p hp => hf p (Finset.mem_insert_of_mem hp))
            rw [Finset.sum_insert ha, ht]
            rcases hf a (Finset.mem_insert_self a s) with h0 | h1
            · exact ⟨t, by simp [h0]⟩
            · exact ⟨t + 1, by push_cast; linarith⟩
        exact hsum_nat _ _ hterm_bin
      obtain ⟨t, ht⟩ := hrest_nat
      have hz := hz_bin ⟨i₀.val + j.val, hlt⟩
      rw [hconv_val] at hz
      have hrest_eq : rest = (t : ℝ) := ht
      have hyt := hy_nn j
      rcases hz with hz0 | hz1
      · left; linarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
      · have ht0 : t = 0 ∨ t = 1 := by
          by_contra hc
          push Not at hc
          have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
          linarith
        rcases ht0 with rfl | rfl
        · right; push_cast at hrest_eq; linarith
        · left; push_cast at hrest_eq; linarith
  intro j
  exact haux (m - j.val) j rfl

/-- Reduction theorem (MO 512339): if a positive constant `C` satisfies
`C * defect x * defect y ≤ defect (conv x y)` for all nonnegative `x, y : Fin (n+1) → ℝ`,
then every factorization of a binary polynomial into monic nonnegative polynomials of degree
`n` has both factors binary. -/
theorem unfair_zero_one_of_defect_ineq {n : ℕ} {C : ℝ} (hC : 0 < C)
    (hineq : ∀ x y : Fin (n + 1) → ℝ,
      (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) →
      C * defect x * defect y ≤ defect (conv x y))
    {x y : Fin (n + 1) → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hy_nn : ∀ j, 0 ≤ y j)
    (hx_top : x ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hy_top : y ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hz_bin : isBinary (conv x y)) :
    isBinary x ∧ isBinary y := by
  have hz_zero : defect (conv x y) = 0 := by
    rw [defect_eq_zero_iff_isBinaryMultiple]
    · exact ⟨1, by norm_num, hz_bin⟩
    · intro k
      unfold conv
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact mul_nonneg (hx_nn i) (hy_nn j)
      · rfl
  have hle : C * defect x * defect y ≤ 0 := by
    calc C * defect x * defect y ≤ defect (conv x y) := hineq x y hx_nn hy_nn
      _ = 0 := hz_zero
  have hfx_nn : 0 ≤ defect x := defect_nonneg hx_nn
  have hfy_nn : 0 ≤ defect y := defect_nonneg hy_nn
  have hprod_zero : defect x * defect y = 0 := by
    nlinarith
  have hbin_of_top : ∀ {v : Fin (n + 1) → ℝ}, (∀ i, 0 ≤ v i) →
      v ⟨n, Nat.lt_succ_self n⟩ = 1 → defect v = 0 → isBinary v := by
    intro v hv htop hdv
    obtain ⟨c, _, hc⟩ := (defect_eq_zero_iff_isBinaryMultiple hv).mp hdv
    have hc1 : c = 1 := by
      have := hc ⟨n, Nat.lt_succ_self n⟩
      rw [htop] at this
      exact (this.resolve_left one_ne_zero).symm
    subst hc1
    exact hc
  rcases mul_eq_zero.mp hprod_zero with hfx | hfy
  · have hx_bin : isBinary x := hbin_of_top hx_nn hx_top hfx
    have hy_bin : isBinary y := isBinary_of_isBinary_conv_left hx_bin hy_nn hz_bin ⟨⟨n, Nat.lt_succ_self n⟩, hx_top⟩
    exact ⟨hx_bin, hy_bin⟩
  · have hy_bin : isBinary y := hbin_of_top hy_nn hy_top hfy
    have hcomm : conv y x = conv x y := by
      funext k
      unfold conv
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm, mul_comm]
    have hx_bin : isBinary x := isBinary_of_isBinary_conv_left hy_bin hx_nn (by rwa [hcomm]) ⟨⟨n, Nat.lt_succ_self n⟩, hy_top⟩
    exact ⟨hx_bin, hy_bin⟩

end ProofGen.MO512339
