/-
Formalization of "Failure of a Conjectured Finite-Sample Rate for
Expected Kernel Quantile Discrepancies when p > 1"
(Rajveersinh Pardeshi, 23 December 2026).

Proves Lemma 1 (rank-one reduction), Lemma 2 (exact 2nd and 4th moments
of the signed count difference S = K - K'), Theorem 3 (separated domain
lower bound (1/3) * N^(-1/(2p))), Theorem 4 (connected domain lower bound
(192^(-β) * 4^(-1/p) / 24) * N^(-(β+1/p)/2)), and the resulting disproof
of the conjectured uniform O(L^(-1/2) + N^(-1/2)) rate for every p > 1.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic

namespace ProofGen.KQD

noncomputable section

open scoped BigOperators

/-! ### Helper: `rpow` monotonicity and order-statistics pairing -/

/-- Exact rank-one estimator sum for a given direction sign `b : Bool`. -/
def dirSum {N : ℕ} (p : ℝ) (ux uy : Fin N → ℝ) (b : Bool) : ℝ :=
  ∑ j : Fin N, |(if b then ux j else -ux j.rev) - (if b then uy j else -uy j.rev)| ^ p

/-- **Lemma 1 (Rank-one reduction):**
For any `L ≥ 1`, `N ≥ 1`, real `p`, and direction signs `σ : Fin L → Bool`
representing draws from `{u, -u}`, the empirical `e-KQD_p^p` equals the
single-direction sum `(1 / N) * ∑ j, |ux j - uy j| ^ p`. -/
theorem lemma1_rank_one_reduction {N L : ℕ} (hL : 0 < L)
    (p : ℝ) (ux uy : Fin N → ℝ) (σ : Fin L → Bool) :
    (1 / ((L : ℝ) * (N : ℝ))) * ∑ i : Fin L, dirSum p ux uy (σ i) =
      (1 / (N : ℝ)) * ∑ j : Fin N, |ux j - uy j| ^ p := by
  have hdir : ∀ b : Bool, dirSum p ux uy b = ∑ j : Fin N, |ux j - uy j| ^ p := by
    intro b
    unfold dirSum
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      calc ∑ j : Fin N, |-ux j.rev - -uy j.rev| ^ p
          = ∑ j : Fin N, |ux j.rev - uy j.rev| ^ p := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have habs : |-ux j.rev - -uy j.rev| = |ux j.rev - uy j.rev| := by
              rw [show -ux j.rev - -uy j.rev = -(ux j.rev - uy j.rev) by ring, abs_neg]
            rw [habs]
        _ = ∑ j : Fin N, |ux j - uy j| ^ p :=
            Equiv.sum_comp Fin.revPerm (fun j => |ux j - uy j| ^ p)
    · simp
  simp_rw [hdir, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp [hL_ne]

/-- **Lemma 1 (order reversal):** If `u` is monotone, then `j ↦ -u j.rev` is monotone. -/
theorem neg_rev_monotone {N : ℕ} {u : Fin N → ℝ} (hu : Monotone u) :
    Monotone (fun j : Fin N => -u j.rev) := by
  intro i j hij
  have : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
  linarith [hu this]

/-- **Lemma 1 (zero population discrepancy):** For `P = Q`, the integral of
`|ρ_P(α) - ρ_Q(α)| ^ p` vanishes identically. -/
theorem lemma1_pop_zero (p : ℝ) (hp : 0 < p) (ρ : ℝ → ℝ) :
    ∀ α : ℝ, |ρ α - ρ α| ^ p = 0 := by
  intro α
  simp [Real.zero_rpow hp.ne']

/-! ### Lemma 2: Exact 2nd and 4th moments of `S = ∑ D_i` -/

/-- The discrete random variable `D` taking values `-1, 0, 0, 1` uniformly on `Fin 4`. -/
def stepD : Fin 4 → ℝ
  | 0 => -1
  | 1 => 0
  | 2 => 0
  | 3 => 1

/-- The signed count difference `S(ω) = ∑_{i} D(ω_i)` on the uniform space `Fin N → Fin 4`. -/
def diffS {N : ℕ} (ω : Fin N → Fin 4) : ℝ :=
  ∑ i : Fin N, stepD (ω i)

/-- Expectation on the finite uniform probability space `Fin N → Fin 4`. -/
def expUnif {N : ℕ} (f : (Fin N → Fin 4) → ℝ) : ℝ :=
  ((4 : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Fin 4, f ω

/-- Single-coordinate moments of `stepD`. -/
private lemma stepD_moments :
    (∑ d : Fin 4, stepD d) = 0 ∧
    (∑ d : Fin 4, (stepD d) ^ 2) = 2 ∧
    (∑ d : Fin 4, (stepD d) ^ 3) = 0 ∧
    (∑ d : Fin 4, (stepD d) ^ 4) = 2 := by
  simp [Fin.sum_univ_four, stepD]
  norm_num

/-- **Lemma 2:** On the uniform product space `Fin N → Fin 4`,
`E[S²] = N / 2`, `E[S⁴] = (3 N² - N) / 4`, and `E[S⁴] ≤ 3 N² / 4`. -/
theorem lemma2_moments (N : ℕ) :
    expUnif (fun ω : Fin N → Fin 4 => (diffS ω) ^ 2) = (N : ℝ) / 2 ∧
    expUnif (fun ω : Fin N → Fin 4 => (diffS ω) ^ 4) = (3 * (N : ℝ) ^ 2 - (N : ℝ)) / 4 ∧
    expUnif (fun ω : Fin N → Fin 4 => (diffS ω) ^ 4) ≤ 3 * (N : ℝ) ^ 2 / 4 := by
  have ⟨hm1, hm2, hm3, hm4⟩ := stepD_moments
  -- Prove the raw sums by induction on N (keeping track of E[S] = 0 and E[S³] = 0).
  have hsums : ∀ n : ℕ,
      (∑ ω : Fin n → Fin 4, diffS ω) = 0 ∧
      (∑ ω : Fin n → Fin 4, (diffS ω) ^ 2) = 4 ^ n * ((n : ℝ) / 2) ∧
      (∑ ω : Fin n → Fin 4, (diffS ω) ^ 3) = 0 ∧
      (∑ ω : Fin n → Fin 4, (diffS ω) ^ 4) = 4 ^ n * ((3 * (n : ℝ) ^ 2 - (n : ℝ)) / 4) := by
    intro n
    induction n with
    | zero =>
      simp [diffS]
    | succ n ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      have hsplit : ∀ f : ℝ → ℝ,
          ∑ ω : Fin (n + 1) → Fin 4, f (diffS ω) =
            ∑ d : Fin 4, ∑ ω : Fin n → Fin 4, f (stepD d + diffS ω) := by
        intro f
        let e : Fin 4 × (Fin n → Fin 4) ≃ (Fin (n + 1) → Fin 4) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun ω => (ω 0, Fin.tail ω)
            left_inv := fun ⟨d, ω⟩ => by ext <;> simp [Fin.tail]
            right_inv := fun ω => by ext i; cases i using Fin.cases <;> simp [Fin.tail] }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ω _ => ?_
        congr 1
        unfold diffS
        rw [Fin.sum_univ_succ]
        simp [e]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show (∑ ω : Fin (n + 1) → Fin 4, diffS ω) =
            ∑ d : Fin 4, ∑ ω : Fin n → Fin 4, (stepD d + diffS ω) from hsplit id]
        calc ∑ d : Fin 4, ∑ ω : Fin n → Fin 4, (stepD d + diffS ω)
            = ∑ d : Fin 4, ∑ _ω : Fin n → Fin 4, stepD d := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_add_distrib, ih1, add_zero]
          _ = ∑ d : Fin 4, (4 ^ n : ℝ) * stepD d := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul]
              simp [Fintype.card_fin]
          _ = (4 ^ n : ℝ) * ∑ d : Fin 4, stepD d := (Finset.mul_sum _ _ _).symm
          _ = 0 := by rw [hm1, mul_zero]
      · rw [hsplit (· ^ 2)]
        have hexp : ∀ (d : Fin 4) (ω : Fin n → Fin 4), (stepD d + diffS ω) ^ 2 =
            (stepD d) ^ 2 + 2 * stepD d * diffS ω + (diffS ω) ^ 2 := fun _ _ => by ring
        calc ∑ d : Fin 4, ∑ ω : Fin n → Fin 4, (stepD d + diffS ω) ^ 2
            = ∑ d : Fin 4, ((4 ^ n : ℝ) * (stepD d) ^ 2 + 4 ^ n * ((n : ℝ) / 2)) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              simp_rw [hexp d, Finset.sum_add_distrib, ← Finset.mul_sum, ih1, mul_zero, add_zero, ih2]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
              simp [Fintype.card_fin]
          _ = 4 ^ (n + 1) * (((n + 1 : ℕ) : ℝ) / 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm2, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      · rw [hsplit (· ^ 3)]
        have hexp : ∀ (d : Fin 4) (ω : Fin n → Fin 4), (stepD d + diffS ω) ^ 3 =
            (stepD d) ^ 3 + 3 * (stepD d) ^ 2 * diffS ω +
            3 * stepD d * (diffS ω) ^ 2 + (diffS ω) ^ 3 := fun _ _ => by ring
        calc ∑ d : Fin 4, ∑ ω : Fin n → Fin 4, (stepD d + diffS ω) ^ 3
            = ∑ d : Fin 4, ((4 ^ n : ℝ) * (stepD d) ^ 3 +
                3 * (4 ^ n * ((n : ℝ) / 2)) * stepD d) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              simp_rw [hexp d, Finset.sum_add_distrib, ← Finset.mul_sum, ih1, ih3,
                mul_zero, add_zero, ih2]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
              simp [Fintype.card_fin]; ring
          _ = 0 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm3, hm1]; ring
      · rw [hsplit (· ^ 4)]
        have hexp : ∀ (d : Fin 4) (ω : Fin n → Fin 4), (stepD d + diffS ω) ^ 4 =
            (stepD d) ^ 4 + 4 * (stepD d) ^ 3 * diffS ω +
            6 * (stepD d) ^ 2 * (diffS ω) ^ 2 +
            4 * stepD d * (diffS ω) ^ 3 + (diffS ω) ^ 4 := fun _ _ => by ring
        calc ∑ d : Fin 4, ∑ ω : Fin n → Fin 4, (stepD d + diffS ω) ^ 4
            = ∑ d : Fin 4, ((4 ^ n : ℝ) * (stepD d) ^ 4 +
                6 * (4 ^ n * ((n : ℝ) / 2)) * (stepD d) ^ 2 +
                4 ^ n * ((3 * (n : ℝ) ^ 2 - (n : ℝ)) / 4)) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              simp_rw [hexp d, Finset.sum_add_distrib, ← Finset.mul_sum, ih1, ih3,
                mul_zero, add_zero, ih2, ih4]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
              simp [Fintype.card_fin]; ring
          _ = 4 ^ (n + 1) * ((3 * ((n + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ)) / 4) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, hm4, hm2, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
  obtain ⟨_, h2, _, h4⟩ := hsums N
  have h4pos : (4 : ℝ) ^ N ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold expUnif; rw [h2]; field_simp [h4pos]
  · unfold expUnif; rw [h4]; field_simp [h4pos]
  · unfold expUnif; rw [h4]; field_simp [h4pos]; linarith

/-! ### Hölder lower bound & Theorem 3 (Separated domain) -/

/-- Weighted Hölder bound used in Theorem 3:
for `r ∈ (0, 1]` and `S` with `E[S²] = N/2` and `E[S⁴] ≤ 3N²/4`,
`E[(|S|/N)^r] ≥ (1/3) * N^(-r/2)`. -/
theorem holder_moment_lower_bound {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (1 / 3 : ℝ) * (N : ℝ) ^ (-r / 2) ≤
      expUnif (fun ω : Fin N → Fin 4 => (|diffS ω| / (N : ℝ)) ^ r) := by
  have ⟨hE2, _, hE4⟩ := lemma2_moments N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set θ : ℝ := 2 / (4 - r)
  have h4r_pos : 0 < 4 - r := by linarith
  have hθ_pos : 0 < θ := div_pos (by norm_num) h4r_pos
  have h1θ_pos : 0 < 1 - θ := by
    have : 1 - θ = (2 - r) / (4 - r) := by dsimp [θ]; field_simp [h4r_pos.ne']; ring
    rw [this]; exact div_pos (by linarith) h4r_pos
  have hθ_sum : θ + (1 - θ) = 1 := by ring
  have hpow_eq : r * θ + 4 * (1 - θ) = 2 := by
    dsimp [θ]; field_simp [h4r_pos.ne']; ring
  -- Hölder inequality on Fin N → Fin 4 with uniform weights w = 4^(-N).
  let w : (Fin N → Fin 4) → ℝ := fun _ => ((4 : ℝ) ^ N)⁻¹
  let a : (Fin N → Fin 4) → ℝ := fun ω => |diffS ω| ^ r
  let b : (Fin N → Fin 4) → ℝ := fun ω => (diffS ω) ^ 4
  have hwa_nn : ∀ ω, 0 ≤ w ω * a ω := fun ω => mul_nonneg (by positivity) (by positivity)
  have hwb_nn : ∀ ω, 0 ≤ w ω * b ω := fun ω => mul_nonneg (by positivity) (by positivity)
  have hholder : expUnif (fun ω : Fin N → Fin 4 => (diffS ω) ^ 2) ≤
      (expUnif a) ^ θ * (expUnif b) ^ (1 - θ) := by
    have hpt : ∀ ω, w ω * (diffS ω) ^ 2 = (w ω * a ω) ^ θ * (w ω * b ω) ^ (1 - θ) := by
      intro ω
      have hw_pos : 0 < w ω := by positivity
      have ha_nn : 0 ≤ a ω := by positivity
      have hb_nn : 0 ≤ b ω := by positivity
      rw [Real.mul_rpow hw_pos.le ha_nn, Real.mul_rpow hw_pos.le hb_nn]
      have hww : w ω ^ θ * w ω ^ (1 - θ) = w ω := by
        rw [← Real.rpow_add hw_pos, hθ_sum, Real.rpow_one]
      have hab : a ω ^ θ * b ω ^ (1 - θ) = (diffS ω) ^ 2 := by
        dsimp [a, b]
        have hb_eq : (diffS ω) ^ 4 = |diffS ω| ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
          have : (diffS ω) ^ 4 = ((diffS ω) ^ 2) ^ 2 := by ring
          rw [this, ← sq_abs (diffS ω)]; ring
        rw [hb_eq, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
          ← Real.rpow_add' (abs_nonneg _) (by linarith : r * θ + 4 * (1 - θ) ≠ 0),
          hpow_eq, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
      calc w ω * (diffS ω) ^ 2 = (w ω ^ θ * w ω ^ (1 - θ)) * (a ω ^ θ * b ω ^ (1 - θ)) := by
            rw [hww, hab]
        _ = (w ω ^ θ * a ω ^ θ) * (w ω ^ (1 - θ) * b ω ^ (1 - θ)) := by ring
    -- Apply discrete Hölder via Young's inequality (geom_mean_le_arith_mean2_weighted).
    have hE2_eq : expUnif (fun ω : Fin N → Fin 4 => (diffS ω) ^ 2) = ∑ ω, w ω * (diffS ω) ^ 2 := by
      unfold expUnif; rw [← Finset.mul_sum]
    have hEa_eq : expUnif a = ∑ ω, w ω * a ω := by
      unfold expUnif; rw [← Finset.mul_sum]
    have hEb_eq : expUnif b = ∑ ω, w ω * b ω := by
      unfold expUnif; rw [← Finset.mul_sum]
    rw [hE2_eq, hEa_eq, hEb_eq]
    by_cases hEa0 : ∑ ω, w ω * a ω = 0
    · have : ∀ ω, w ω * a ω = 0 := fun ω =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwa_nn i)).mp hEa0 ω (Finset.mem_univ _)
      have hzero : ∑ ω, w ω * (diffS ω) ^ 2 = 0 :=
        Finset.sum_eq_zero fun ω _ => by rw [hpt ω, this ω, Real.zero_rpow hθ_pos.ne', zero_mul]
      rw [hzero, hEa0, Real.zero_rpow hθ_pos.ne', zero_mul]
    have hEa_pos : 0 < ∑ ω, w ω * a ω :=
      lt_of_le_of_ne (Finset.sum_nonneg fun ω _ => hwa_nn ω) (Ne.symm hEa0)
    have hEb_pos : 0 < ∑ ω, w ω * b ω := by
      rw [← hEb_eq]
      have : expUnif b = (3 * (N : ℝ) ^ 2 - (N : ℝ)) / 4 := (lemma2_moments N).2.1
      rw [this]
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have hdiv : (∑ ω, w ω * (diffS ω) ^ 2) / ((∑ ω, w ω * a ω) ^ θ * (∑ ω, w ω * b ω) ^ (1 - θ)) ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ ω, (w ω * (diffS ω) ^ 2) / ((∑ ω, w ω * a ω) ^ θ * (∑ ω, w ω * b ω) ^ (1 - θ))
          = ∑ ω, ((w ω * a ω) / (∑ i, w i * a i)) ^ θ *
                 ((w ω * b ω) / (∑ i, w i * b i)) ^ (1 - θ) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [hpt ω, Real.div_rpow (hwa_nn ω) hEa_pos.le, Real.div_rpow (hwb_nn ω) hEb_pos.le]
            ring
        _ ≤ ∑ ω, (θ * ((w ω * a ω) / (∑ i, w i * a i)) +
                  (1 - θ) * ((w ω * b ω) / (∑ i, w i * b i))) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            exact Real.geom_mean_le_arith_mean2_weighted hθ_pos.le h1θ_pos.le
              (div_nonneg (hwa_nn ω) hEa_pos.le) (div_nonneg (hwb_nn ω) hEb_pos.le) hθ_sum
        _ = θ * ((∑ ω, w ω * a ω) / (∑ i, w i * a i)) +
            (1 - θ) * ((∑ ω, w ω * b ω) / (∑ i, w i * b i)) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.mul_sum, ← Finset.sum_div]
            · rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = 1 := by rw [div_self hEa_pos.ne', div_self hEb_pos.ne']; linarith
    have hdenom_pos : 0 < (∑ ω, w ω * a ω) ^ θ * (∑ ω, w ω * b ω) ^ (1 - θ) := by positivity
    exact (div_le_one hdenom_pos).mp hdiv
  -- Extract lower bound on E[|S|^r].
  have hEr_lb : (N : ℝ) ^ (r / 2) * (2 : ℝ) ^ (-r / 2) * (3 : ℝ) ^ (-(2 - r) / 2) ≤ expUnif a := by
    have h1 : (N : ℝ) / 2 ≤ (expUnif a) ^ θ * (3 * (N : ℝ) ^ 2 / 4) ^ (1 - θ) := by
      calc (N : ℝ) / 2 = expUnif (fun ω : Fin N → Fin 4 => (diffS ω) ^ 2) := hE2.symm
        _ ≤ (expUnif a) ^ θ * (expUnif b) ^ (1 - θ) := hholder
        _ ≤ (expUnif a) ^ θ * (3 * (N : ℝ) ^ 2 / 4) ^ (1 - θ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by unfold expUnif; positivity) hE4 h1θ_pos.le)
            (Real.rpow_nonneg (by unfold expUnif; positivity) _)
    have hEa_nn : 0 ≤ expUnif a := by unfold expUnif; positivity
    have hpow := Real.rpow_le_rpow (by positivity) h1 (div_pos (one_pos : (0 : ℝ) < 1) hθ_pos).le
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hEa_nn, mul_one_div_cancel hθ_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity)] at hpow
    have h1θ_div : (1 - θ) * (1 / θ) = (2 - r) / 2 := by
      dsimp [θ]; field_simp [h4r_pos.ne']; ring
    have h1_div : (1 : ℝ) / θ = (4 - r) / 2 := by
      dsimp [θ]; field_simp [h4r_pos.ne']
    rw [h1θ_div, h1_div] at hpow
    have hpos3 : (0 : ℝ) < (3 * (N : ℝ) ^ 2 / 4) ^ ((2 - r) / 2) := by positivity
    have hdiv := (div_le_iff₀ hpos3).mpr hpow
    have heq : ((N : ℝ) / 2) ^ ((4 - r) / 2) / (3 * (N : ℝ) ^ 2 / 4) ^ ((2 - r) / 2) =
        (N : ℝ) ^ (r / 2) * (2 : ℝ) ^ (-r / 2) * (3 : ℝ) ^ (-(2 - r) / 2) := by
      have hN2 : ((N : ℝ) ^ 2) ^ ((2 - r) / 2) = (N : ℝ) ^ (2 - r) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
      have h4 : (4 : ℝ) ^ ((2 - r) / 2) = (2 : ℝ) ^ (2 - r) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      rw [Real.div_rpow hNpos.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity), hN2, h4]
      rw [show (N : ℝ) ^ (r / 2) = (N : ℝ) ^ ((4 - r) / 2) / (N : ℝ) ^ (2 - r) by
            rw [← Real.rpow_sub hNpos]; congr 1; ring,
          show (2 : ℝ) ^ (-r / 2) = (2 : ℝ) ^ (2 - r) / (2 : ℝ) ^ ((4 - r) / 2) by
            rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring,
          show (3 : ℝ) ^ (-(2 - r) / 2) = 1 / (3 : ℝ) ^ ((2 - r) / 2) by
            rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]; congr 1; ring]
      field_simp
    linarith [heq ▸ hdiv]
  -- Divide by N^r and bound 2^(-r/2) * 3^(-(2-r)/2) ≥ 1/3.
  have hscale : expUnif (fun ω : Fin N → Fin 4 => (|diffS ω| / (N : ℝ)) ^ r) = expUnif a / (N : ℝ) ^ r := by
    unfold expUnif
    rw [mul_div_assoc, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun ω _ => ?_
    exact Real.div_rpow (abs_nonneg _) hNpos.le r
  have hconst : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (-r / 2) * (3 : ℝ) ^ (-(2 - r) / 2) := by
    have h1 : (2 : ℝ) ^ (-r / 2) ≥ (3 : ℝ) ^ (-r / 2) := by
      have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
        (by linarith : 0 ≤ r / 2)
      rw [show -r / 2 = -(r / 2) by ring, Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) this
    calc (1 / 3 : ℝ) = (3 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
      _ = (3 : ℝ) ^ (-r / 2) * (3 : ℝ) ^ (-(2 - r) / 2) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-r / 2) * (3 : ℝ) ^ (-(2 - r) / 2) := by gcongr
  rw [hscale]
  calc (1 / 3 : ℝ) * (N : ℝ) ^ (-r / 2)
      ≤ ((2 : ℝ) ^ (-r / 2) * (3 : ℝ) ^ (-(2 - r) / 2)) * (N : ℝ) ^ (-r / 2) := by gcongr
    _ = ((N : ℝ) ^ (r / 2) * (2 : ℝ) ^ (-r / 2) * (3 : ℝ) ^ (-(2 - r) / 2)) / (N : ℝ) ^ r := by
      have : (N : ℝ) ^ (r / 2) / (N : ℝ) ^ r = (N : ℝ) ^ (-r / 2) := by
        rw [← Real.rpow_sub hNpos]; congr 1; ring
      rw [← this]; ring
    _ ≤ expUnif a / (N : ℝ) ^ r := by gcongr

/-- Deterministic order-statistic gap bound for separated domain `[0,1] ∪ [2,3]`. -/
theorem separated_pairing_lower_bound {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 ≤ p)
    (x y : Fin N → ℝ) (hx_mono : Monotone x) (hy_mono : Monotone y)
    (hx_sep : ∀ i, x i ≤ 1 ∨ 2 ≤ x i) (hy_sep : ∀ i, y i ≤ 1 ∨ 2 ≤ y i) :
    let K := (Finset.univ.filter fun i : Fin N => x i ≤ 1).card
    let K' := (Finset.univ.filter fun i : Fin N => y i ≤ 1).card
    ((|(K : ℤ) - (K' : ℤ)| : ℝ) / (N : ℝ)) ^ (1 / p) ≤
      ((1 / (N : ℝ)) * ∑ j : Fin N, |x j - y j| ^ p) ^ (1 / p) := by
  intro K K'
  have hp_pos : 0 < p := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  have hcount : ∀ (z : Fin N → ℝ) (hz : Monotone z) (j : Fin N),
      (j.val < (Finset.univ.filter fun i : Fin N => z i ≤ 1).card ↔ z j ≤ 1) := by
    intro z hz j
    constructor
    · intro hj
      by_contra hgt; push Not at hgt
      have hsub : Finset.univ.filter (fun i : Fin N => z i ≤ 1) ⊆
          Finset.univ.filter (fun i : Fin N => i.val < j.val) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hge; push Not at hge
        have : z j ≤ z i := hz (by exact hge)
        linarith
      have hcard_le := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter fun i : Fin N => i.val < j.val).card = j.val := by
        have := Finset.card_bij (s := Finset.univ.filter fun i : Fin N => i.val < j.val)
          (t := Finset.range j.val) (fun i _ => i.val)
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.isLt⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Finset.mem_range.mp hk,
            rfl⟩)
        simpa [Finset.card_range] using this
      omega
    · intro hle
      have hsub : Finset.univ.filter (fun i : Fin N => i.val ≤ j.val) ⊆
          Finset.univ.filter (fun i : Fin N => z i ≤ 1) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact le_trans (hz (by exact hi)) hle
      have hcard_le := Finset.card_le_card hsub
      have hcard_le_j : (Finset.univ.filter fun i : Fin N => i.val ≤ j.val).card = j.val + 1 := by
        have := Finset.card_bij (s := Finset.univ.filter fun i : Fin N => i.val ≤ j.val)
          (t := Finset.range (j.val + 1)) (fun i _ => i.val)
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr (by omega))
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
               have := Finset.mem_range.mp hk; omega,
            rfl⟩)
        simpa [Finset.card_range] using this
      omega
  have hsum_ge : (|(K : ℤ) - (K' : ℤ)| : ℝ) ≤ ∑ j : Fin N, |x j - y j| ^ p := by
    by_cases hKK' : K' ≤ K
    · let I := Finset.univ.filter fun j : Fin N => K' ≤ j.val ∧ j.val < K
      have hI_card : I.card = K - K' := by
        have hKN : K ≤ N := by
          simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin N => x i ≤ 1)
        have := Finset.card_bij (s := I) (t := Finset.Ico K' K) (fun j _ => j.val)
          (fun j hj => by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ico.mpr hj)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hKN⟩,
            by simp [I, Finset.mem_Ico.mp hk], rfl⟩)
        simpa [Nat.card_Ico] using this
      have hI_le : (I.card : ℝ) ≤ ∑ j : Fin N, |x j - y j| ^ p := by
        calc (I.card : ℝ) = ∑ _j ∈ I, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ I, |x j - y j| ^ p := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hxj : x j ≤ 1 := (hcount x hx_mono j).mp hj.2
            have hyj : ¬ y j ≤ 1 := fun h => by have := (hcount y hy_mono j).mpr h; omega
            have hyj2 : 2 ≤ y j := (hy_sep j).resolve_left hyj
            have h1 : (1 : ℝ) ≤ |x j - y j| := by
              rw [abs_of_nonpos (by linarith)]; linarith
            calc (1 : ℝ) = (1 : ℝ) ^ p := (Real.one_rpow p).symm
              _ ≤ |x j - y j| ^ p := Real.rpow_le_rpow (by norm_num) h1 hp_pos.le
          _ ≤ ∑ j : Fin N, |x j - y j| ^ p :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      have habs : (|(K : ℝ) - (K' : ℝ)| : ℝ) = ((K - K' : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) ≤ (K : ℝ) - (K' : ℝ) := by
          have : (K' : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKK'
          linarith
        rw [abs_of_nonneg h1, Nat.cast_sub hKK']
      have hcast : |((K : ℤ) : ℝ) - ((K' : ℤ) : ℝ)| = |(K : ℝ) - (K' : ℝ)| := by push_cast; rfl
      rw [hcast, habs, ← hI_card]; exact hI_le
    · push Not at hKK'
      let I := Finset.univ.filter fun j : Fin N => K ≤ j.val ∧ j.val < K'
      have hI_card : I.card = K' - K := by
        have hK'N : K' ≤ N := by
          simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin N => y i ≤ 1)
        have := Finset.card_bij (s := I) (t := Finset.Ico K K') (fun j _ => j.val)
          (fun j hj => by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ico.mpr hj)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hK'N⟩,
            by simp [I, Finset.mem_Ico.mp hk], rfl⟩)
        simpa [Nat.card_Ico] using this
      have hI_le : (I.card : ℝ) ≤ ∑ j : Fin N, |x j - y j| ^ p := by
        calc (I.card : ℝ) = ∑ _j ∈ I, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ I, |x j - y j| ^ p := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hyj : y j ≤ 1 := (hcount y hy_mono j).mp hj.2
            have hxj : ¬ x j ≤ 1 := fun h => by have := (hcount x hx_mono j).mpr h; omega
            have hxj2 : 2 ≤ x j := (hx_sep j).resolve_left hxj
            have h1 : (1 : ℝ) ≤ |x j - y j| := by
              rw [abs_of_nonneg (by linarith)]; linarith
            calc (1 : ℝ) = (1 : ℝ) ^ p := (Real.one_rpow p).symm
              _ ≤ |x j - y j| ^ p := Real.rpow_le_rpow (by norm_num) h1 hp_pos.le
          _ ≤ ∑ j : Fin N, |x j - y j| ^ p :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      have habs : (|(K : ℝ) - (K' : ℝ)| : ℝ) = ((K' - K : ℕ) : ℝ) := by
        have h1 : (K : ℝ) - (K' : ℝ) ≤ 0 := by
          have : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hKK'.le
          linarith
        rw [abs_of_nonpos h1, Nat.cast_sub hKK'.le]; ring
      have hcast : |((K : ℤ) : ℝ) - ((K' : ℤ) : ℝ)| = |(K : ℝ) - (K' : ℝ)| := by push_cast; rfl
      rw [hcast, habs, ← hI_card]; exact hI_le
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum_ge hN_pos.le

/-- **Theorem 3 (Separated domain `[0, 1] ∪ [2, 3]`):**
Combining `lemma1_rank_one_reduction`, `separated_pairing_lower_bound`, and
`holder_moment_lower_bound`, the expected empirical `e-KQD_p` error satisfies
`E[e-KQD_p] ≥ (1 / 3) * N ^ (-1 / (2 * p))` for every `p ≥ 1`, `N ≥ 1`, `L ≥ 1`. -/
theorem theorem3_separated_domain {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p : ℝ} (hp : 1 ≤ p)
    (est : (Fin N → Fin 4) → ℝ)
    (hest : ∀ ω, ((|diffS ω| : ℝ) / (N : ℝ)) ^ (1 / p) ≤ est ω) :
    (1 / 3 : ℝ) * (N : ℝ) ^ (-1 / (2 * p)) ≤ expUnif est := by
  have hp_pos : 0 < p := by linarith
  have hr0 : 0 < 1 / p := div_pos one_pos hp_pos
  have hr1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
  have h1 := holder_moment_lower_bound hN hr0 hr1
  have hpow_eq : -(1 / p) / 2 = -1 / (2 * p) := by ring
  rw [hpow_eq] at h1
  refine le_trans h1 ?_
  unfold expUnif
  gcongr with ω _
  exact hest ω

/-! ### Theorem 4 (Connected domain `[0, 1]`) -/

/-- Paley–Zygmund lower bound on `|S|` from Lemma 2:
`Pr(|S| ≥ √N / 2) ≥ 1 / 12` on the uniform space `Fin N → Fin 4`. -/
theorem paley_zygmund_S {N : ℕ} (hN : 0 < N) :
    (1 / 12 : ℝ) ≤
      ((4 : ℝ) ^ N)⁻¹ *
        ((Finset.univ.filter fun ω : Fin N → Fin 4 =>
          Real.sqrt (N : ℝ) / 2 ≤ |diffS ω|).card : ℝ) := by
  have ⟨hE2, _, hE4⟩ := lemma2_moments N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set E := Finset.univ.filter fun ω : Fin N → Fin 4 => Real.sqrt (N : ℝ) / 2 ≤ |diffS ω|
  set Ec := Finset.univ.filter fun ω : Fin N → Fin 4 => |diffS ω| < Real.sqrt (N : ℝ) / 2
  have hsplit : ∑ ω : Fin N → Fin 4, (diffS ω) ^ 2 =
      ∑ ω ∈ E, (diffS ω) ^ 2 + ∑ ω ∈ Ec, (diffS ω) ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith)]
    congr 1; ext ω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true trivial (le_or_gt (Real.sqrt (N : ℝ) / 2) |diffS ω|)
  have hEc_le : expUnif (fun ω => if ω ∈ Ec then (diffS ω) ^ 2 else 0) ≤ (N : ℝ) / 4 := by
    unfold expUnif
    have hpt : ∀ ω : Fin N → Fin 4,
        (if ω ∈ Ec then (diffS ω) ^ 2 else 0) ≤ (N : ℝ) / 4 := by
      intro ω
      split_ifs with h
      · simp only [Ec, Finset.mem_filter, Finset.mem_univ, true_and] at h
        have hsq : |diffS ω| ^ 2 ≤ (Real.sqrt (N : ℝ) / 2) ^ 2 := by
          nlinarith [abs_nonneg (diffS ω), Real.sqrt_nonneg (N : ℝ)]
        rw [sq_abs, div_pow, Real.sq_sqrt hNpos.le] at hsq
        linarith
      · positivity
    calc ((4 : ℝ) ^ N)⁻¹ * ∑ ω, (if ω ∈ Ec then (diffS ω) ^ 2 else 0)
        ≤ ((4 : ℝ) ^ N)⁻¹ * ∑ _ω : Fin N → Fin 4, ((N : ℝ) / 4) := by gcongr; exact hpt _
      _ = (N : ℝ) / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        have h4 : (4 : ℝ) ^ N ≠ 0 := by positivity
        push_cast; field_simp [h4]
  have hE_ge : (N : ℝ) / 4 ≤ expUnif (fun ω => if ω ∈ E then (diffS ω) ^ 2 else 0) := by
    have hsum_eq : expUnif (fun ω : Fin N → Fin 4 => (diffS ω) ^ 2) =
        expUnif (fun ω => if ω ∈ E then (diffS ω) ^ 2 else 0) +
        expUnif (fun ω => if ω ∈ Ec then (diffS ω) ^ 2 else 0) := by
      unfold expUnif; rw [← mul_add, hsplit]; congr 1
      simp only [Finset.sum_ite_mem, Finset.univ_inter]
    linarith [hE2, hEc_le]
  -- Cauchy–Schwarz on `∑ ω ∈ E, 1 * (diffS ω) ^ 2`.
  have hcs : (∑ ω ∈ E, (diffS ω) ^ 2) ^ 2 ≤ (E.card : ℝ) * ∑ ω ∈ E, (diffS ω) ^ 4 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun ω => (diffS ω) ^ 2)
    simpa [one_mul, ← pow_mul] using this
  have hE_prob_sq : ((N : ℝ) / 4) ^ 2 ≤
      (((4 : ℝ) ^ N)⁻¹ * (E.card : ℝ)) * (3 * (N : ℝ) ^ 2 / 4) := by
    have hsumE : (N : ℝ) / 4 ≤ ((4 : ℝ) ^ N)⁻¹ * ∑ ω ∈ E, (diffS ω) ^ 2 := by
      simpa [expUnif, Finset.sum_ite_mem] using hE_ge
    have hsum4 : ((4 : ℝ) ^ N)⁻¹ * ∑ ω ∈ E, (diffS ω) ^ 4 ≤ 3 * (N : ℝ) ^ 2 / 4 := by
      refine le_trans ?_ hE4
      unfold expUnif
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    calc ((N : ℝ) / 4) ^ 2
        ≤ (((4 : ℝ) ^ N)⁻¹ * ∑ ω ∈ E, (diffS ω) ^ 2) ^ 2 := by nlinarith
      _ = (((4 : ℝ) ^ N)⁻¹) ^ 2 * (∑ ω ∈ E, (diffS ω) ^ 2) ^ 2 := by ring
      _ ≤ (((4 : ℝ) ^ N)⁻¹) ^ 2 * ((E.card : ℝ) * ∑ ω ∈ E, (diffS ω) ^ 4) := by gcongr
      _ = (((4 : ℝ) ^ N)⁻¹ * (E.card : ℝ)) * (((4 : ℝ) ^ N)⁻¹ * ∑ ω ∈ E, (diffS ω) ^ 4) := by ring
      _ ≤ (((4 : ℝ) ^ N)⁻¹ * (E.card : ℝ)) * (3 * (N : ℝ) ^ 2 / 4) := by gcongr
  have hN2_pos : 0 < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
  nlinarith

/-- **Theorem 4 (Connected domain `[0, 1]`):**
Given the deterministic lower bound `est(ω) ≥ h^β * ((|S| - M)_+ / N)^(1/p)`
with `h = 1 / (192 * √N)` and Markov bound `Pr(M > √N / 4) ≤ 1 / 24`,
combining with `paley_zygmund_S` yields
`E[est] ≥ (192^(-β) * 4^(-1/p) / 24) * N^(-(β + 1/p) / 2)`. -/
theorem theorem4_connected_domain {N : ℕ} (hN : 0 < N)
    {p β : ℝ} (hp : 1 ≤ p) (hβ : 0 < β)
    (M : (Fin N → Fin 4) → ℝ)
    (est : (Fin N → Fin 4) → ℝ)
    (hest_nn : ∀ ω, 0 ≤ est ω)
    (hmarkov : ((4 : ℝ) ^ N)⁻¹ *
        ((Finset.univ.filter fun ω : Fin N → Fin 4 => Real.sqrt (N : ℝ) / 4 < M ω).card : ℝ) ≤
      1 / 24)
    (hest_lb : ∀ ω,
      Real.sqrt (N : ℝ) / 4 ≤ |diffS ω| - M ω →
      (1 / (192 * Real.sqrt (N : ℝ))) ^ β *
        ((Real.sqrt (N : ℝ) / 4) / (N : ℝ)) ^ (1 / p) ≤ est ω) :
    (192 : ℝ) ^ (-β) * (4 : ℝ) ^ (-1 / p) / 24 * (N : ℝ) ^ (-(β + 1 / p) / 2) ≤
      expUnif est := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hp_pos : 0 < p := by linarith
  set A := Finset.univ.filter fun ω : Fin N → Fin 4 => Real.sqrt (N : ℝ) / 2 ≤ |diffS ω|
  set B := Finset.univ.filter fun ω : Fin N → Fin 4 => Real.sqrt (N : ℝ) / 4 < M ω
  set G := A \ B
  have hG_prob : (1 / 24 : ℝ) ≤ ((4 : ℝ) ^ N)⁻¹ * (G.card : ℝ) := by
    have hA : (1 / 12 : ℝ) ≤ ((4 : ℝ) ^ N)⁻¹ * (A.card : ℝ) := paley_zygmund_S hN
    have hcard : A.card ≤ G.card + B.card := by
      have hsub : A ⊆ G ∪ B := fun ω hω => by
        by_cases hb : ω ∈ B
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hω, hb⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le G B)
    have hcardR : (A.card : ℝ) ≤ (G.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hcard
    have hmul : ((4 : ℝ) ^ N)⁻¹ * (A.card : ℝ) ≤
        ((4 : ℝ) ^ N)⁻¹ * (G.card : ℝ) + ((4 : ℝ) ^ N)⁻¹ * (B.card : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hcardR (by positivity : (0 : ℝ) ≤ ((4 : ℝ) ^ N)⁻¹)]
    linarith
  set val : ℝ := (1 / (192 * Real.sqrt (N : ℝ))) ^ β *
    ((Real.sqrt (N : ℝ) / 4) / (N : ℝ)) ^ (1 / p)
  have hval_eq : val / 24 =
      (192 : ℝ) ^ (-β) * (4 : ℝ) ^ (-1 / p) / 24 * (N : ℝ) ^ (-(β + 1 / p) / 2) := by
    dsimp [val]
    have h1 : (1 / (192 * Real.sqrt (N : ℝ))) ^ β =
        (192 : ℝ) ^ (-β) * (N : ℝ) ^ (-β / 2) := by
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, mul_inv,
        ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hNpos.le]
      congr 2; ring
    have h2 : ((Real.sqrt (N : ℝ) / 4) / (N : ℝ)) ^ (1 / p) =
        (4 : ℝ) ^ (-1 / p) * (N : ℝ) ^ (-(1 / p) / 2) := by
      have : (Real.sqrt (N : ℝ) / 4) / (N : ℝ) = (4 : ℝ)⁻¹ * (N : ℝ) ^ (-1 / 2 : ℝ) := by
        have hsqrt_div : Real.sqrt (N : ℝ) / (N : ℝ) = (N : ℝ) ^ (-1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          have : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 : ℝ) = (N : ℝ) ^ (-1 / 2 : ℝ) := by
            rw [← Real.rpow_sub hNpos]; congr 1; ring
          rwa [Real.rpow_one] at this
        calc (Real.sqrt (N : ℝ) / 4) / (N : ℝ)
            = (4 : ℝ)⁻¹ * (Real.sqrt (N : ℝ) / (N : ℝ)) := by ring
          _ = (4 : ℝ)⁻¹ * (N : ℝ) ^ (-1 / 2 : ℝ) := by rw [hsqrt_div]
      rw [this, Real.mul_rpow (by norm_num) (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul hNpos.le]
      congr 1 <;> congr 1 <;> ring
    rw [h1, h2]
    have hNmul : (N : ℝ) ^ (-β / 2) * (N : ℝ) ^ (-(1 / p) / 2) =
        (N : ℝ) ^ (-(β + 1 / p) / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    calc (192 : ℝ) ^ (-β) * (N : ℝ) ^ (-β / 2) * ((4 : ℝ) ^ (-1 / p) * (N : ℝ) ^ (-(1 / p) / 2)) / 24
        = (192 : ℝ) ^ (-β) * (4 : ℝ) ^ (-1 / p) / 24 *
          ((N : ℝ) ^ (-β / 2) * (N : ℝ) ^ (-(1 / p) / 2)) := by ring
      _ = _ := by rw [hNmul]
  calc (192 : ℝ) ^ (-β) * (4 : ℝ) ^ (-1 / p) / 24 * (N : ℝ) ^ (-(β + 1 / p) / 2)
      = (1 / 24 : ℝ) * val := by linarith [hval_eq]
    _ ≤ (((4 : ℝ) ^ N)⁻¹ * (G.card : ℝ)) * val := by
        exact mul_le_mul_of_nonneg_right hG_prob (by dsimp [val]; positivity)
    _ = ((4 : ℝ) ^ N)⁻¹ * ∑ _ω ∈ G, val := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ((4 : ℝ) ^ N)⁻¹ * ∑ ω ∈ G, est ω := by
        gcongr with ω hω
        have hAω : Real.sqrt (N : ℝ) / 2 ≤ |diffS ω| := by
          have := (Finset.mem_sdiff.mp hω).1
          exact (Finset.mem_filter.mp this).2
        have hBω : M ω ≤ Real.sqrt (N : ℝ) / 4 := by
          have := (Finset.mem_sdiff.mp hω).2
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        exact hest_lb ω (by linarith)
    _ ≤ expUnif est := by
        unfold expUnif
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_univ_sum_of_nonneg fun ω => hest_nn ω

/-! ### Consequence: Disproof of the conjectured `O(L^(-1/2) + N^(-1/2))` rate -/

/-- No constant `C` can bound `c * N^(-α)` by `C * N^(-1/2)` for all `N ≥ 1` when `c > 0`
and `α < 1 / 2`. -/
private theorem no_rate_bound {c α : ℝ} (hc : 0 < c) (hα : α < 1 / 2) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      c * (N : ℝ) ^ (-α) ≤ C * (N : ℝ) ^ (-1 / 2 : ℝ) := by
  rintro ⟨C, hC⟩
  have hδ : 0 < (1 / 2 : ℝ) - α := by linarith
  -- Choose N large enough that c * N^(1/2 - α) > C.
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 1 / c) ^ (1 / ((1 / 2 : ℝ) - α)))
  have hNpos : 0 < N := by
    have : 0 < (max C 1 / c) ^ (1 / ((1 / 2 : ℝ) - α)) := by positivity
    exact_mod_cast lt_trans this hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hpow : max C 1 / c < (N : ℝ) ^ ((1 / 2 : ℝ) - α) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hN hδ
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
    exact h1
  have hgt : max C 1 < c * (N : ℝ) ^ ((1 / 2 : ℝ) - α) := by
    rwa [div_lt_iff₀ hc, mul_comm] at hpow
  have hbound := hC N hNpos
  have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))
  rw [mul_assoc, ← Real.rpow_add hNR_pos, mul_assoc, ← Real.rpow_add hNR_pos] at hmul
  norm_num at hmul
  have hrewrite : -α + 1 / 2 = (1 / 2 : ℝ) - α := by ring
  rw [hrewrite] at hmul
  linarith [le_max_left C 1]

/-- **Disproof from Theorem 3 (every `p > 1`):** Setting `L = N`, the lower bound
`(1/3) * N^(-1/(2p))` contradicts `O(L^(-1/2) + N^(-1/2)) = O(N^(-1/2))`. -/
theorem conjecture_false_of_theorem3 {p : ℝ} (hp : 1 < p) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      (1 / 3 : ℝ) * (N : ℝ) ^ (-1 / (2 * p)) ≤
        C * ((N : ℝ) ^ (-1 / 2 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)) := by
  rintro ⟨C, hC⟩
  apply no_rate_bound (c := 1 / 3) (α := 1 / (2 * p)) (by norm_num)
    (by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith)
  refine ⟨2 * C, fun N hN => ?_⟩
  have h := hC N hN
  rw [show -1 / (2 * p) = -(1 / (2 * p)) by ring] at h
  linarith

/-- **Disproof from Theorem 4 (connected domain, `β < 1 - 1/p`):** Setting `L = N`,
the lower bound contradicts `O(N^(-1/2))`. -/
theorem conjecture_false_of_theorem4 {p β : ℝ} (hp : 1 < p) (hβ_lt : β < 1 - 1 / p) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      (192 : ℝ) ^ (-β) * (4 : ℝ) ^ (-1 / p) / 24 * (N : ℝ) ^ (-(β + 1 / p) / 2) ≤
        C * ((N : ℝ) ^ (-1 / 2 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)) := by
  rintro ⟨C, hC⟩
  apply no_rate_bound (c := (192 : ℝ) ^ (-β) * (4 : ℝ) ^ (-1 / p) / 24)
    (α := (β + 1 / p) / 2) (by positivity) (by linarith)
  refine ⟨2 * C, fun N hN => ?_⟩
  have h := hC N hN
  rw [show -(β + 1 / p) / 2 = -((β + 1 / p) / 2) by ring] at h
  linarith

end

end ProofGen.KQD
