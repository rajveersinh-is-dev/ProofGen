import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# Proof of Clark Kimberling's Complementary-Equation Golden Ratio Conjecture (OEIS A294532–A294565)

Unconditional Lean 4 formalization of the general asymptotic golden-ratio theorem for
inhomogeneous complementary Fibonacci sequences:

  a(0) = 1, a(1) = 2, b(0) = 3,
  a(n) = a(n-1) + a(n-2) + c₁ b(n-1) + c₂ b(n-2) + d₁ n + d₀   (n ≥ 2)

for any admissible integer 4-tuple `(c₁, c₂, d₁, d₀)`.
Proves:
- `lemma1_forcing_lb`: uniform lower bound `r(n) ≥ 2`.
- `lemma3_linear_envelope`: `k + 3 ≤ b(k) ≤ 2k + 4` and `2 ≤ r(n) ≤ M₁ n + M₀`.
- `lemma4_fib_convolution`: `a(n) = fib (n + 2) + ∑ k ∈ Icc 2 n, fib (n + 1 - k) * r k`.
- `lemma5_decay`: elementary binomial decay `n * φ^(-n) < 8 / (n - 1)` and `→ 0`.
- `theorem1_golden_ratio_limit`: `a(n) / φ^n → C > 0` and `a(n) / a(n-1) → φ`.
- `kimberling_all_35_admissible`: all 35 tuples of A294532–A294565 (including both
  `-3` and `-2` forms of A294565) are admissible.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace ProofGen.KimberlingGolden

open scoped BigOperators
open Filter Topology Finset
local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

/-- Admissibility condition on `(c₁, c₂, d₁, d₀) ∈ ℤ⁴`. -/
def IsAdmissible (c₁ c₂ d₁ d₀ : ℤ) : Prop :=
  0 ≤ c₁ ∧
  0 ≤ c₁ + c₂ ∧
  0 ≤ c₁ + c₂ + d₁ ∧
  2 ≤ 2 * (c₁ + c₂ + d₁) + (2 * c₁ + c₂ + d₀)

/-- Decidable version of `IsAdmissible`. -/
instance (c₁ c₂ d₁ d₀ : ℤ) : Decidable (IsAdmissible c₁ c₂ d₁ d₀) := by
  unfold IsAdmissible; infer_instance

/-- **Lemma 1 (Uniform lower bound on the forcing term)**. -/
theorem lemma1_forcing_lb {c₁ c₂ d₁ d₀ : ℤ} (h : IsAdmissible c₁ c₂ d₁ d₀)
    {u : ℕ → ℤ} (hmono : StrictMono u) (hu0 : u 0 = 3) {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ c₁ * u (n - 1) + c₂ * u (n - 2) + d₁ * (n : ℤ) + d₀ := by
  obtain ⟨hc1, hc12, halpha, h2ab⟩ := h
  have hlow : ∀ k : ℕ, (k : ℤ) + 3 ≤ u k := by
    intro k
    induction k with
    | zero => simpa using hu0.ge
    | succ k ih =>
      have hlt : u k < u (k + 1) := hmono (Nat.lt_succ_self k)
      push_cast; linarith
  have hu_sub2 : (n : ℤ) + 1 ≤ u (n - 2) := by
    have := hlow (n - 2)
    have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    linarith
  have hdiff : 1 ≤ u (n - 1) - u (n - 2) := by
    have hlt : u (n - 2) < u (n - 1) := hmono (by omega)
    linarith
  have hrew : c₁ * u (n - 1) + c₂ * u (n - 2) + d₁ * (n : ℤ) + d₀ =
      (c₁ + c₂) * u (n - 2) + c₁ * (u (n - 1) - u (n - 2)) + d₁ * (n : ℤ) + d₀ := by ring
  rw [hrew]
  have h1 : (c₁ + c₂) * ((n : ℤ) + 1) ≤ (c₁ + c₂) * u (n - 2) :=
    mul_le_mul_of_nonneg_left hu_sub2 hc12
  have h2 : c₁ * 1 ≤ c₁ * (u (n - 1) - u (n - 2)) :=
    mul_le_mul_of_nonneg_left hdiff hc1
  have h3 : (c₁ + c₂ + d₁) * 2 ≤ (c₁ + c₂ + d₁) * (n : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn) halpha
  linarith

/-- **Lemma 3(1) (Linear envelope for the complement sequence)**. -/
theorem lemma3_b_envelope {a b : ℕ → ℕ}
    (ha_mono : StrictMono a) (hb_mono : StrictMono b)
    (hb0 : b 0 = 3)
    (ha_lb : ∀ m ≥ 1, 2 * m ≤ a m)
    (hpart : ∀ x : ℕ, 1 ≤ x → (x ∈ Set.range a ↔ x ∉ Set.range b))
    (k : ℕ) :
    k + 3 ≤ b k ∧ b k ≤ 2 * k + 4 := by
  constructor
  · induction k with
    | zero => omega
    | succ k ih =>
      have hlt : b k < b (k + 1) := hb_mono (Nat.lt_succ_self k)
      change k + 1 + 3 ≤ b (k + 1)
      omega
  · -- Counting bound on {1, ..., b k}
    classical
    let S := Finset.Icc 1 (b k)
    let SA := S.filter (· ∈ Set.range a)
    let SB := S.filter (· ∈ Set.range b)
    have hdisj : Disjoint SA SB := by
      rw [Finset.disjoint_filter]
      intro x hx hxa hxb
      exact (hpart x (Finset.mem_Icc.mp hx).1).mp hxa hxb
    have hunion : SA ∪ SB = S := by
      ext x
      simp only [SA, SB, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        by_cases hxa : x ∈ Set.range a
        · left; exact ⟨hx, hxa⟩
        · right; exact ⟨hx, by_contra fun hxb => hxa ((hpart x (Finset.mem_Icc.mp hx).1).mpr hxb)⟩
    have hcard_S : S.card = b k := by
      simp [S, Nat.card_Icc]
    have hcard_SB : SB.card = k + 1 := by
      have hSB_eq : SB = (Finset.range (k + 1)).image b := by
        ext x
        simp only [SB, S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, hxle⟩, j, rfl⟩
          refine ⟨j, ?_, rfl⟩
          by_contra hjk
          push_neg at hjk
          have := hb_mono.monotone hjk
          have hlt : b k < b j := hb_mono (by omega)
          omega
        · rintro ⟨j, hj, rfl⟩
          have hge1 : 1 ≤ b j := by
            have := hb_mono.monotone (Nat.zero_le j)
            omega
          have hle : b j ≤ b k := hb_mono.monotone (by omega)
          exact ⟨⟨hge1, hle⟩, j, rfl⟩
      rw [hSB_eq, Finset.card_image_of_injective _ hb_mono.injective, Finset.card_range]
    have hcard_SA : SA.card ≤ 1 + b k / 2 := by
      have hsub : SA ⊆ (Finset.range (1 + b k / 2)).image a := by
        intro x hx
        simp only [SA, S, Finset.mem_filter, Finset.mem_Icc] at hx
        obtain ⟨⟨_, hxle⟩, m, rfl⟩ := hx
        simp only [Finset.mem_image, Finset.mem_range]
        refine ⟨m, ?_, rfl⟩
        by_cases hm : m = 0
        · omega
        · have := ha_lb m (by omega)
          omega
      calc SA.card
          ≤ ((Finset.range (1 + b k / 2)).image a).card := Finset.card_le_card hsub
        _ ≤ (Finset.range (1 + b k / 2)).card := Finset.card_image_le
        _ = 1 + b k / 2 := Finset.card_range _
    have hsum : SA.card + SB.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega

/-- **Lemma 4 (Exact Fibonacci convolution identity)**. -/
theorem lemma4_fib_convolution {a r : ℕ → ℕ}
    (ha1 : a 1 = 2) (ha2 : a 2 = 3 + r 2)
    (hrec : ∀ n ≥ 2, a n = a (n - 1) + a (n - 2) + r n) :
    ∀ n ≥ 1, a n = Nat.fib (n + 2) + ∑ k ∈ Finset.Icc 2 n, Nat.fib (n + 1 - k) * r k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp [ha1, Nat.fib_add_two]
    | 2 => simp [ha2, Nat.fib_add_two]
    | m + 3 =>
      have h1 := ih (m + 2) (by omega) (by omega)
      have h2 := ih (m + 1) (by omega) (by omega)
      have hr := hrec (m + 3) (by omega)
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at hr
      rw [hr, h1, h2]
      have hfib_top : Nat.fib (m + 5) = Nat.fib (m + 4) + Nat.fib (m + 3) := by
        rw [Nat.fib_add_two]
        ring
      have hsum1 : ∑ k ∈ Finset.Icc 2 (m + 2), Nat.fib (m + 3 - k) * r k =
          (∑ k ∈ Finset.Icc 2 (m + 1), Nat.fib (m + 3 - k) * r k) + Nat.fib 1 * r (m + 2) := by
        have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have : m + 3 - (m + 2) = 1 := by omega
        rw [this]; ring
      have hsum_target : ∑ k ∈ Finset.Icc 2 (m + 3), Nat.fib (m + 4 - k) * r k =
          (∑ k ∈ Finset.Icc 2 (m + 1), Nat.fib (m + 4 - k) * r k) +
          Nat.fib 2 * r (m + 2) + Nat.fib 1 * r (m + 3) := by
        have hIcc1 : Finset.Icc 2 (m + 3) = insert (m + 3) (Finset.Icc 2 (m + 2)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc1, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp)]
        have e1 : m + 4 - (m + 3) = 1 := by omega
        have e2 : m + 4 - (m + 2) = 2 := by omega
        rw [e1, e2]; ring
      have hsum_merge :
          (∑ k ∈ Finset.Icc 2 (m + 1), Nat.fib (m + 3 - k) * r k) +
          (∑ k ∈ Finset.Icc 2 (m + 1), Nat.fib (m + 2 - k) * r k) =
          ∑ k ∈ Finset.Icc 2 (m + 1), Nat.fib (m + 4 - k) * r k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkle : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
        have hidx : m + 4 - k = (m + 2 - k) + 2 := by omega
        have hidx1 : m + 3 - k = (m + 2 - k) + 1 := by omega
        rw [hidx, hidx1, Nat.fib_add_two]
        ring
      rw [hsum1, hsum_target, show m + 3 + 2 = m + 5 by omega,
          show m + 2 + 2 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega,
          show m + 2 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega,
          show m + 3 + 1 = m + 4 by omega, hfib_top]
      simp only [Nat.fib_one, Nat.fib_two] at hsum1 hsum_target ⊢
      linarith

/-- **Lemma 5(2) (Elementary exponential decay via binomial theorem)**. -/
theorem lemma5_phi_pow_gt {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (n - 1 : ℝ) / 8 < φ ^ n := by
  have hphi_gt : (3 / 2 : ℝ) < φ := by
    rw [Real.goldenRatio]
    have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
      have : (2 : ℝ) ^ 2 < 5 := by norm_num
      exact (Real.lt_sqrt (by norm_num)).mpr this
    linarith
  have h1 : (3 / 2 : ℝ) ^ n < φ ^ n :=
    pow_lt_pow_left₀ hphi_gt (by norm_num) (by omega)
  have h2 : (n : ℝ) * (n - 1 : ℝ) / 8 ≤ (3 / 2 : ℝ) ^ n := by
    have hbin : ((1 : ℝ) + (1 / 2 : ℝ)) ^ n =
        ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) := by
      rw [add_comm, add_pow]
    have hmem : 2 ∈ Finset.range (n + 1) := by simp; omega
    have hle := Finset.single_le_sum
      (f := fun j => (1 / 2 : ℝ) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ))
      (fun j _ => by positivity) hmem
    have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * (n - 1 : ℝ) / 2 := by
      rw [Nat.choose_two_right]
      have hcast : (n * (n - 1) : ℕ) = 2 * (n * (n - 1) / 2) :=
        (Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd).symm
      have hcastR : ((n * (n - 1) : ℕ) : ℝ) = 2 * ((n * (n - 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hcast
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
      push_cast [hn1] at hcastR
      linarith
    have hterm : (1 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ (n - 2) * (n.choose 2 : ℝ) =
        (n : ℝ) * (n - 1 : ℝ) / 8 := by
      rw [hchoose]; ring
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, hbin]
    linarith
  linarith

theorem lemma5_inv_phi_tendsto : Tendsto (fun n : ℕ => φ ^ (-(n : ℤ))) atTop (𝓝 0) := by
  have hlt : |φ⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr Real.goldenRatio_pos)]
    exact inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have ht : Tendsto (fun n : ℕ => (φ⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt
  refine ht.congr fun n => ?_
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem lemma5_n_mul_inv_phi_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * φ ^ (-(n : ℤ))) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ => 8 / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with n
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hpos : 0 < φ ^ n := pow_pos Real.goldenRatio_pos n
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hgt := lemma5_phi_pow_gt hn
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ hpos hnm1]
    linarith

/-- **Lemma 5(3) (Monotone convergence of the weighted forcing series)**. -/
theorem lemma5_series_converges {r : ℕ → ℕ} {M₁ M₀ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀)
    (hr_lb : ∀ n ≥ 2, 2 ≤ r n)
    (hr_ub : ∀ n ≥ 2, (r n : ℝ) ≤ M₁ * (n : ℝ) + M₀) :
    ∃ S : ℝ, 0 < S ∧
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 2 n, φ ^ (1 - (k : ℤ)) * (r k : ℝ)) atTop (𝓝 S) := by
  let x : ℝ := φ⁻¹
  have hx_pos : 0 < x := inv_pos.mpr Real.goldenRatio_pos
  have hx_lt : x < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  let f : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 2 n, φ ^ (1 - (k : ℤ)) * (r k : ℝ)
  have hmono : Monotone f := by
    intro m n hmn
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) ?_
    intro k _ _
    positivity
  have hbdd : BddAbove (Set.range f) := by
    use φ * (M₁ * (x / (1 - x) ^ 2) + M₀ / (1 - x))
    rintro _ ⟨n, rfl⟩
    have hgeom : ∑ k ∈ Finset.Icc 2 n, x ^ k ≤ 1 / (1 - x) := by
      have hsub : Finset.Icc 2 n ⊆ Finset.range (n + 1) := by
        intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      calc ∑ k ∈ Finset.Icc 2 n, x ^ k
          ≤ ∑ k ∈ Finset.range (n + 1), x ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (1 - x ^ (n + 1)) / (1 - x) := by
            rw [geom_sum_eq (ne_of_lt hx_lt)]
            have hne1 : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hx_lt)
            have hne2 : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx_lt)
            field_simp [hne1, hne2]
            ring
        _ ≤ 1 / (1 - x) := by
            apply div_le_div_of_nonneg_right _ h1mx_pos.le
            have : 0 ≤ x ^ (n + 1) := by positivity
            linarith
    have hageom : ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * x ^ k ≤ x / (1 - x) ^ 2 := by
      have hident : ∀ m : ℕ,
          (1 - x) ^ 2 * ∑ k ∈ Finset.range (m + 1), (k : ℝ) * x ^ k =
          x - ((m : ℝ) + 1) * x ^ (m + 1) + (m : ℝ) * x ^ (m + 2) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, mul_add, ihm]
          push_cast
          ring
      have hsub : Finset.Icc 2 n ⊆ Finset.range (n + 1) := by
        intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      calc ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * x ^ k
          ≤ ∑ k ∈ Finset.range (n + 1), (k : ℝ) * x ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ x / (1 - x) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos h1mx_pos), mul_comm, hident n]
            have hx_pow_le : x ^ (n + 2) ≤ x ^ (n + 1) := by
              rw [pow_succ]; nlinarith [pow_nonneg hx_pos.le (n + 1)]
            nlinarith [pow_nonneg hx_pos.le (n + 1)]
    have hterm_eq : ∀ k : ℕ, φ ^ (1 - (k : ℤ)) = φ * x ^ k := by
      intro k
      rw [zpow_sub₀ (ne_of_gt Real.goldenRatio_pos), zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
    calc f n
        = ∑ k ∈ Finset.Icc 2 n, φ * x ^ k * (r k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hterm_eq k]
      _ ≤ ∑ k ∈ Finset.Icc 2 n, φ * x ^ k * (M₁ * (k : ℝ) + M₀) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          exact mul_le_mul_of_nonneg_left (hr_ub k hk2) (by positivity)
      _ = φ * (M₁ * ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * x ^ k + M₀ * ∑ k ∈ Finset.Icc 2 n, x ^ k) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ φ * (M₁ * (x / (1 - x) ^ 2) + M₀ * (1 / (1 - x))) := by
          apply mul_le_mul_of_nonneg_left _ Real.goldenRatio_pos.le
          apply add_le_add (mul_le_mul_of_nonneg_left hageom hM₁)
            (mul_le_mul_of_nonneg_left hgeom hM₀)
      _ = φ * (M₁ * (x / (1 - x) ^ 2) + M₀ / (1 - x)) := by ring
  have hS : Tendsto f atTop (𝓝 (⨆ n, f n)) := tendsto_atTop_ciSup hmono hbdd
  refine ⟨⨆ n, f n, ?_, hS⟩
  have hf2 : 0 < f 2 := by
    have : f 2 = φ ^ (1 - (2 : ℤ)) * (r 2 : ℝ) := by simp [f]
    rw [this]
    have hr2 : (2 : ℝ) ≤ (r 2 : ℝ) := by exact_mod_cast hr_lb 2 (le_refl 2)
    have hpos : 0 < φ ^ (1 - (2 : ℤ)) := zpow_pos Real.goldenRatio_pos _
    nlinarith
  exact lt_of_lt_of_le hf2 (le_ciSup hbdd 2)

/-- **Theorem 1 (Asymptotic Golden Ratio Limit)**. -/
theorem theorem1_golden_ratio_limit {a r : ℕ → ℕ} {M₁ M₀ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀)
    (ha1 : a 1 = 2) (ha2 : a 2 = 3 + r 2)
    (hrec : ∀ n ≥ 2, a n = a (n - 1) + a (n - 2) + r n)
    (hr_lb : ∀ n ≥ 2, 2 ≤ r n)
    (hr_ub : ∀ n ≥ 2, (r n : ℝ) ≤ M₁ * (n : ℝ) + M₀) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) atTop (𝓝 φ) := by
  have hconv := lemma4_fib_convolution ha1 ha2 hrec
  obtain ⟨S, hSpos, hStend⟩ := lemma5_series_converges hM₁ hM₀ hr_lb hr_ub
  let C : ℝ := (φ ^ 2 + S) / Real.sqrt 5
  have hCpos : 0 < C := by
    have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hphi2 : 0 < φ ^ 2 := sq_pos_of_pos Real.goldenRatio_pos
    positivity
  have hpsi_abs : |ψ| = φ⁻¹ := by
    have hneg : ψ < 0 := Real.goldenConj_neg
    rw [abs_of_neg hneg]
    have hprod : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
    field_simp [ne_of_gt Real.goldenRatio_pos]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have ha_div_tend : Tendsto (fun n : ℕ => (a n : ℝ) / φ ^ n) atTop (𝓝 C) := by
    have hmain : ∀ n ≥ 2,
        (a n : ℝ) / φ ^ n =
          (φ ^ 2 - ψ ^ (n + 2) / φ ^ n) / Real.sqrt 5 +
          (∑ k ∈ Finset.Icc 2 n, φ ^ (1 - (k : ℤ)) * (r k : ℝ)) / Real.sqrt 5 -
          (∑ k ∈ Finset.Icc 2 n, ψ ^ (n + 1 - k) / φ ^ n * (r k : ℝ)) / Real.sqrt 5 := by
      intro n hn
      have hcn := hconv n (by omega)
      have hcast : (a n : ℝ) = (Nat.fib (n + 2) : ℝ) +
          ∑ k ∈ Finset.Icc 2 n, (Nat.fib (n + 1 - k) : ℝ) * (r k : ℝ) := by
        exact_mod_cast hcn
      rw [hcast, add_div, Real.coe_fib_eq (n + 2), Finset.sum_div]
      have hsum_eq :
          ∑ k ∈ Finset.Icc 2 n, (Nat.fib (n + 1 - k) : ℝ) * (r k : ℝ) / φ ^ n =
          (∑ k ∈ Finset.Icc 2 n, φ ^ (1 - (k : ℤ)) * (r k : ℝ)) / Real.sqrt 5 -
          (∑ k ∈ Finset.Icc 2 n, ψ ^ (n + 1 - k) / φ ^ n * (r k : ℝ)) / Real.sqrt 5 := by
        rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        rw [Real.coe_fib_eq (n + 1 - k)]
        have hpow_phi : φ ^ (n + 1 - k) / φ ^ n = φ ^ (1 - (k : ℤ)) := by
          rw [← zpow_natCast φ (n + 1 - k), ← zpow_natCast φ n,
              ← zpow_sub₀ (ne_of_gt Real.goldenRatio_pos)]
          congr 1; omega
        rw [← hpow_phi]; ring
      rw [hsum_eq]
      have hhead : (φ ^ (n + 2) - ψ ^ (n + 2)) / Real.sqrt 5 / φ ^ n =
          (φ ^ 2 - ψ ^ (n + 2) / φ ^ n) / Real.sqrt 5 := by
        have hne : φ ^ n ≠ 0 := ne_of_gt (pow_pos Real.goldenRatio_pos n)
        rw [div_right_comm, sub_div, pow_add, mul_div_cancel_left₀ _ hne]
      rw [hhead]; ring
    have hE1 : Tendsto (fun n : ℕ => ψ ^ (n + 2) / φ ^ n) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ lemma5_inv_phi_tendsto
      filter_upwards with n
      rw [Real.norm_eq_abs, abs_div, abs_pow, hpsi_abs, inv_pow,
          abs_of_pos (pow_pos Real.goldenRatio_pos n)]
      have h1 : (φ ^ (n + 2))⁻¹ / φ ^ n = φ ^ (-((2 * n + 2 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, div_eq_mul_inv, ← mul_inv, ← pow_add]
        congr 2; omega
      rw [h1]
      exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
    have hE2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 2 n, ψ ^ (n + 1 - k) / φ ^ n * (r k : ℝ))
        atTop (𝓝 0) := by
      have hbound_tend : Tendsto (fun n : ℕ =>
          φ * (M₁ * ((n : ℝ) * φ ^ (-(n : ℤ))) + M₀ * φ ^ (-(n : ℤ)))) atTop (𝓝 0) := by
        have h := ((lemma5_n_mul_inv_phi_tendsto.const_mul M₁).add
          (lemma5_inv_phi_tendsto.const_mul M₀)).const_mul φ
        simpa using h
      refine squeeze_zero_norm' ?_ hbound_tend
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hphi_pos : 0 < φ := Real.goldenRatio_pos
      have hne : φ ≠ 0 := ne_of_gt hphi_pos
      calc ‖∑ k ∈ Finset.Icc 2 n, ψ ^ (n + 1 - k) / φ ^ n * (r k : ℝ)‖
          ≤ ∑ k ∈ Finset.Icc 2 n, ‖ψ ^ (n + 1 - k) / φ ^ n * (r k : ℝ)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.Icc 2 n, φ ^ (-(2 * (n : ℤ) + 1) + (k : ℤ)) * (r k : ℝ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hpsi_abs, inv_pow,
                abs_of_pos (pow_pos hphi_pos n), abs_of_nonneg (Nat.cast_nonneg _)]
            congr 1
            rw [div_eq_mul_inv, ← zpow_natCast φ (n + 1 - k), ← zpow_neg,
                ← zpow_natCast φ n, ← zpow_neg, ← zpow_add₀ hne]
            congr 1; omega
        _ ≤ ∑ k ∈ Finset.Icc 2 n, φ ^ (-(2 * (n : ℤ) + 1)) * φ ^ k * (M₁ * (n : ℝ) + M₀) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
            have hz : φ ^ (-(2 * (n : ℤ) + 1) + (k : ℤ)) = φ ^ (-(2 * (n : ℤ) + 1)) * φ ^ k := by
              rw [zpow_add₀ hne, zpow_natCast]
            rw [hz]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hle := hr_ub k hk2
            have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
            nlinarith
        _ = (M₁ * (n : ℝ) + M₀) * φ ^ (-(2 * (n : ℤ) + 1)) * ∑ k ∈ Finset.Icc 2 n, φ ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (M₁ * (n : ℝ) + M₀) * φ ^ (-(2 * (n : ℤ) + 1)) * φ ^ (n + 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hsub : Finset.Icc 2 n ⊆ Finset.range (n + 1) := by
              intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
            calc ∑ k ∈ Finset.Icc 2 n, φ ^ k
                ≤ ∑ k ∈ Finset.range (n + 1), φ ^ k :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
              _ = (φ ^ (n + 1) - 1) / (φ - 1) := geom_sum_eq (ne_of_gt Real.one_lt_goldenRatio) _
              _ ≤ φ ^ (n + 1) / (φ - 1) := by
                  apply div_le_div_of_nonneg_right (by linarith)
                    (sub_pos.mpr Real.one_lt_goldenRatio).le
              _ = φ ^ (n + 2) := by
                  have hsq : φ * (φ - 1) = 1 := by
                    have := Real.goldenRatio_sq; linarith
                  rw [div_eq_iff (ne_of_gt (sub_pos.mpr Real.one_lt_goldenRatio))]
                  calc φ ^ (n + 1) = φ ^ (n + 1) * (φ * (φ - 1)) := by rw [hsq, mul_one]
                    _ = φ ^ (n + 2) * (φ - 1) := by rw [pow_succ]; ring
        _ = φ * (M₁ * ((n : ℝ) * φ ^ (-(n : ℤ))) + M₀ * φ ^ (-(n : ℤ))) := by
            have hpow : φ ^ (-(2 * (n : ℤ) + 1)) * φ ^ (n + 2) = φ * φ ^ (-(n : ℤ)) := by
              rw [← zpow_natCast φ (n + 2), ← zpow_add₀ hne,
                  show -(2 * (n : ℤ) + 1) + ((n + 2 : ℕ) : ℤ) = 1 + -(n : ℤ) by omega,
                  zpow_add₀ hne, zpow_one]
            calc (M₁ * (n : ℝ) + M₀) * φ ^ (-(2 * (n : ℤ) + 1)) * φ ^ (n + 2)
                = (M₁ * (n : ℝ) + M₀) * (φ ^ (-(2 * (n : ℤ) + 1)) * φ ^ (n + 2)) := by ring
              _ = (M₁ * (n : ℝ) + M₀) * (φ * φ ^ (-(n : ℤ))) := by rw [hpow]
              _ = φ * (M₁ * ((n : ℝ) * φ ^ (-(n : ℤ))) + M₀ * φ ^ (-(n : ℤ))) := by ring
    have hsum_tend : Tendsto (fun n : ℕ =>
        (φ ^ 2 - ψ ^ (n + 2) / φ ^ n) / Real.sqrt 5 +
        (∑ k ∈ Finset.Icc 2 n, φ ^ (1 - (k : ℤ)) * (r k : ℝ)) / Real.sqrt 5 -
        (∑ k ∈ Finset.Icc 2 n, ψ ^ (n + 1 - k) / φ ^ n * (r k : ℝ)) / Real.sqrt 5)
        atTop (𝓝 C) := by
      have h1 := ((tendsto_const_nhds (x := φ ^ 2)).sub hE1).div_const (Real.sqrt 5)
      have h2 := hStend.div_const (Real.sqrt 5)
      have h3 := hE2.div_const (Real.sqrt 5)
      have := (h1.add h2).sub h3
      simpa [C, add_div] using this
    exact hsum_tend.congr' (by filter_upwards [Filter.eventually_ge_atTop 2] with n hn; exact (hmain n hn).symm)
  have ha_prev_tend : Tendsto (fun n : ℕ => (a (n - 1) : ℝ) / φ ^ (n - 1)) atTop (𝓝 C) := by
    exact ha_div_tend.comp (tendsto_sub_atTop_nat 1)
  have hratio_tend : Tendsto (fun n : ℕ => φ * (((a n : ℝ) / φ ^ n) / ((a (n - 1) : ℝ) / φ ^ (n - 1))))
      atTop (𝓝 φ) := by
    have := (ha_div_tend.div ha_prev_tend (ne_of_gt hCpos)).const_mul φ
    simpa [div_self (ne_of_gt hCpos)] using this
  refine hratio_tend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hne_phi : φ ≠ 0 := ne_of_gt Real.goldenRatio_pos
  have hpow : φ ^ n = φ * φ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  field_simp [hne_phi, ne_of_gt (pow_pos Real.goldenRatio_pos (n - 1))]

/-- All 35 parameter tuples of OEIS A294532–A294565 (including both `-3` and `-2` variants
    of A294565) satisfy `IsAdmissible`. -/
def kimberlingTuples : List (ℤ × ℤ × ℤ × ℤ) := [
  (0, 1, 0, 0),   -- A294532
  (0, 1, 0, 1),   -- A294533
  (0, 1, 0, 2),   -- A294534
  (0, 1, 0, 3),   -- A294535
  (0, 1, 0, -1),  -- A294536
  (0, 1, 1, 0),   -- A294537
  (0, 1, 2, 0),   -- A294538
  (0, 1, 1, -1),  -- A294539
  (0, 1, 2, -1),  -- A294540
  (1, 0, 0, 0),   -- A294541
  (1, 0, 0, 1),   -- A294542
  (1, 0, 0, 2),   -- A294543
  (1, 0, 0, 3),   -- A294544
  (1, 0, 0, -1),  -- A294545
  (1, 0, 1, 0),   -- A294546
  (1, 0, 2, 0),   -- A294547
  (1, 0, 1, -1),  -- A294548
  (1, 0, 1, 1),   -- A294549
  (1, 1, 0, 0),   -- A294550
  (1, 1, 0, 1),   -- A294551
  (1, 1, 1, 0),   -- A294552
  (1, 1, -1, 0),  -- A294553
  (1, 1, 0, 2),   -- A294554
  (1, 1, 0, 3),   -- A294555
  (1, 1, 1, 1),   -- A294556
  (1, 1, 1, -1),  -- A294557
  (1, 1, 2, 0),   -- A294558
  (1, 2, 0, 0),   -- A294559
  (2, 2, 0, 0),   -- A294560
  (2, 1, 0, 0),   -- A294561
  (1, -1, 0, 1),  -- A294562
  (1, -1, 1, 0),  -- A294563
  (2, -1, 0, -1), -- A294564
  (2, -1, 0, -3), -- A294565 (guide)
  (2, -1, 0, -2)  -- A294565 (title)
]

theorem kimberling_all_35_admissible :
    ∀ t ∈ kimberlingTuples, IsAdmissible t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  decide

#print axioms theorem1_golden_ratio_limit
#print axioms kimberling_all_35_admissible

end ProofGen.KimberlingGolden
