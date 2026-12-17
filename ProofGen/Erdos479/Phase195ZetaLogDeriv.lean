module

public import ProofGen.Erdos479.Phase194XiAffine
public import ProofGen.Erdos479.Phase185DigammaLog

/-!
# Wall 1 (Phase 195): the logarithmic derivative of `ζ` from the Hadamard product

Phase 194 proved that the exponential factor of the Hadamard factorization
`Ξ = e^{az+b} · P_w` of the entire extension `Ξ = riemannXi181` of `ξ` is affine, where
`P_w` is the multiplicity-weighted canonical product over the nontrivial zeros of `ζ`
(Phase 191). This file differentiates that factorization logarithmically and combines it
with

* the relation `ζ s = 2 Ξ s π^{s/2} / (s (s-1) Γ(s/2))` for `s ≠ 0, 1`
  (`zeta_eq195`), which is `Λ = Γ_ℝ ζ`, `Γ_ℝ s = π^{-s/2} Γ(s/2)` and `Ξ = s(s-1)/2 · Λ`;
* `logDeriv Γ (s/2) = 1/2 · digamma (s/2)` (chain rule, `digamma = Γ'/Γ`);
* `logDeriv (π^{s/2}) = 1/2 · log π` (`Complex.logDeriv_const_cpow`);

to obtain

`ζ'/ζ s = a + Σ_ρ w(ρ) (1/(s-ρ) + 1/ρ) - 1/s - 1/(s-1) - 1/2 ψ(s/2) + 1/2 log π`

for `s ≠ 0, 1` with `ζ s ≠ 0`.

Everything here is unconditional (given the Phase 194 factorization).
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Filter Finset
open scoped Topology

noncomputable section

/-! ## 1. The relation between `ζ` and `Ξ` -/

/-- **The relation `ζ = 2 Ξ π^{s/2} / (s(s-1)Γ(s/2))`** for `s ≠ 0, 1`.

From `Λ = Γ_ℝ ζ`, `Γ_ℝ s = π^{-s/2} Γ(s/2)` and `Ξ s = (s(s-1)/2) Λ s`:
`ζ = Λ/Γ_ℝ = (2Ξ/(s(s-1))) · π^{s/2}/Γ(s/2)`. -/
theorem zeta_eq195 {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    riemannZeta s = 2 * riemannXi181 s * (Real.pi : ℂ) ^ (s / 2) /
      (s * (s - 1) * Complex.Gamma (s / 2)) := by
  have hζ : riemannZeta s = completedRiemannZeta s / Complex.Gammaℝ s :=
    riemannZeta_def_of_ne_zero h0
  have hΞ : riemannXi181 s = ((s * (s - 1)) / 2) * completedRiemannZeta s := by
    rw [riemannXi181_eq_xi180_of_ne h0 h1]
    rfl
  rw [hζ, hΞ, Complex.Gammaℝ_def]
  have hπ : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  rcases eq_or_ne (Complex.Gamma (s / 2)) 0 with hG | hG
  · simp [hG]
  · have hP : (Real.pi : ℂ) ^ (s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)
    rw [show -s / 2 = -(s / 2) by ring, Complex.cpow_neg]
    field_simp

/-- **`Γ(s/2) ≠ 0` for `s ≠ 0` with `ζ s ≠ 0`:** if `Γ(s/2) = 0` then `s = -2m`; for
`m = 0` this is `s = 0`, and for `m ≥ 1` it is a trivial zero of `ζ`. -/
theorem Gamma_div_two_ne_zero195 {s : ℂ} (h0 : s ≠ 0) (hz : riemannZeta s ≠ 0) :
    Complex.Gamma (s / 2) ≠ 0 := by
  intro hG
  obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff (s / 2)).mp hG
  have hs : s = -2 * (m : ℂ) := by
    have h2 : s / 2 * 2 = s := by ring
    rw [hm] at h2
    rw [← h2]
    ring
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact h0 (by simpa using hs)
  · refine hz ?_
    have h := riemannZeta_neg_two_mul_nat_add_one (m - 1)
    have hm1 : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
      have h' : ((m - 1 + 1 : ℕ) : ℂ) = (m : ℂ) := by
        rw [Nat.sub_add_cancel
          (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hmpos))]
      simpa using h'
    rw [hm1] at h
    rwa [hs]

/-! ## 2. Logarithmic derivatives of the elementary factors -/

/-- The logarithmic derivative of a pointwise product, in `λ`-shape (avoids the
`Pi.mul`/`Pi.div` syntactic mismatch). -/
theorem logDeriv_mul_lambda195 {f g : ℂ → ℂ} {x : ℂ} (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt ℂ f x) (hdg : DifferentiableAt ℂ g x) :
    logDeriv (fun z => f z * g z) x = logDeriv f x + logDeriv g x := by
  change logDeriv (f * g) x = _
  exact logDeriv_mul x hf hg hdf hdg

/-- The logarithmic derivative of a pointwise quotient, in `λ`-shape. -/
theorem logDeriv_div_lambda195 {f g : ℂ → ℂ} {x : ℂ} (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt ℂ f x) (hdg : DifferentiableAt ℂ g x) :
    logDeriv (fun z => f z / g z) x = logDeriv f x - logDeriv g x := by
  change logDeriv (f / g) x = _
  exact logDeriv_div x hf hg hdf hdg

/-- `logDeriv (exp (a z + b)) s = a`. -/
theorem logDeriv_exp_affine195 (a b s : ℂ) :
    logDeriv (fun z : ℂ => Complex.exp (a * z + b)) s = a := by
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (a * z + b))
      (a * Complex.exp (a * s + b)) s := by
    have h : HasDerivAt (fun z : ℂ => a * z + b) a s := by
      simpa using ((hasDerivAt_id s).const_mul a).add_const b
    simpa [mul_comm] using h.cexp
  rw [logDeriv_apply, hd.deriv]
  exact mul_div_cancel_right₀ a (Complex.exp_ne_zero _)

/-- `logDeriv (π^{s/2}) s = 1/2 · log π`, from `Complex.logDeriv_const_cpow` and the
chain rule. -/
theorem logDeriv_cpow_div_two195 (s : ℂ) :
    logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (z / 2)) s =
      (1 / 2) * Complex.log (Real.pi : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have hcomp : logDeriv ((fun z : ℂ => (Real.pi : ℂ) ^ z) ∘ (fun z : ℂ => z / 2)) s =
      logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ z) (s / 2) *
        deriv (fun z : ℂ => z / 2) s :=
    logDeriv_comp (f := fun z : ℂ => (Real.pi : ℂ) ^ z) (g := fun z : ℂ => z / 2)
      (differentiableAt_id.const_cpow (Or.inl hπ)) (by fun_prop)
  rw [show (fun z : ℂ => (Real.pi : ℂ) ^ (z / 2)) =
      ((fun z : ℂ => (Real.pi : ℂ) ^ z) ∘ (fun z : ℂ => z / 2)) from rfl, hcomp,
    Complex.logDeriv_const_cpow hπ]
  have hd : deriv (fun z : ℂ => z / 2) s = 1 / 2 := by
    have h := (hasDerivAt_id s).div_const 2
    exact h.deriv
  rw [hd]
  ring

/-- `logDeriv (Γ (s/2)) s = 1/2 · digamma (s/2)`, from the chain rule and
`digamma = Γ'/Γ`. -/
theorem logDeriv_Gamma_div_two195 {s : ℂ} (hG : Complex.Gamma (s / 2) ≠ 0) :
    logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s =
      (1 / 2) * Complex.digamma (s / 2) := by
  have hpole : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm
    exact hG ((Complex.Gamma_eq_zero_iff _).mpr ⟨m, hm⟩)
  have hcomp : logDeriv (Complex.Gamma ∘ (fun z : ℂ => z / 2)) s =
      logDeriv Complex.Gamma (s / 2) * deriv (fun z : ℂ => z / 2) s :=
    logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2)
      (Complex.differentiableAt_Gamma (s / 2) hpole) (by fun_prop)
  rw [show (fun z : ℂ => Complex.Gamma (z / 2)) =
      Complex.Gamma ∘ (fun z : ℂ => z / 2) from rfl, hcomp, Complex.digamma_def]
  have hd : deriv (fun z : ℂ => z / 2) s = 1 / 2 := by
    have h := (hasDerivAt_id s).div_const 2
    exact h.deriv
  rw [hd]
  ring

/-- `logDeriv (z - 1) s = 1/(s - 1)`. -/
theorem logDeriv_sub_one195 (s : ℂ) : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
  have hd : HasDerivAt (fun z : ℂ => z - 1) 1 s := by
    simpa using (hasDerivAt_id s).sub_const 1
  rw [logDeriv_apply, hd.deriv, one_div]

/-! ## 3. The logarithmic derivative of `Ξ` from the Hadamard factorization -/

/-- **Logarithmic derivative of `Ξ`** given the affine Hadamard factorization
`Ξ = e^{az+b} · P_w` and `s` off the zero set: `Ξ'/Ξ s = a + Σ_ρ w(ρ)(1/(s-ρ) + 1/ρ)`. -/
theorem logDeriv_riemannXi181_eq195 {a b : ℂ}
    (hab : ∀ z, riemannXi181 z = Complex.exp (a * z + b) * riemannProductWeighted191 z)
    {s : ℂ} (hsρ : ∀ ρ : Zero190, s ≠ (ρ : ℂ)) :
    logDeriv riemannXi181 s =
      a + ∑' ρ : Zero190,
        (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
  have hP : riemannProductWeighted191 s ≠ 0 := by
    intro h
    obtain ⟨ρ, hρ⟩ := (riemannProductWeighted191_eq_zero_iff_exists s).mp h
    exact hsρ ρ hρ
  have hfun : riemannXi181 =
      fun z => Complex.exp (a * z + b) * riemannProductWeighted191 z :=
    funext hab
  rw [hfun]
  rw [logDeriv_mul_lambda195 (f := fun z : ℂ => Complex.exp (a * z + b))
    (g := riemannProductWeighted191) (x := s) (Complex.exp_ne_zero _) hP (by fun_prop)
    (differentiable_riemannProductWeighted191 s)]
  rw [logDeriv_exp_affine195, logDeriv_riemannProductWeighted191 s hsρ]

/-! ## 4. The headline: `ζ'/ζ` in terms of the zero sum, `Γ'/Γ` and `log π` -/

/-- **The logarithmic derivative of `ζ` from the Hadamard product.** For the affine
factorization `Ξ = e^{az+b} · P_w` of Phase 194 and `s ≠ 0, 1` with `ζ s ≠ 0`,

`ζ'/ζ s = a + Σ_ρ w(ρ)(1/(s-ρ) + 1/ρ) - 1/s - 1/(s-1) - 1/2 ψ(s/2) + 1/2 log π`.

Proof: differentiate `ζ = 2 Ξ π^{s/2} / (s(s-1)Γ(s/2))` (`zeta_eq195`) logarithmically,
using `logDeriv Ξ = a + Σ` (previous lemma), `logDeriv (π^{s/2}) = 1/2 log π`,
`logDeriv Γ(s/2) = 1/2 ψ(s/2)`. -/
theorem logDeriv_riemannZeta_eq195 {a b : ℂ}
    (hab : ∀ z, riemannXi181 z = Complex.exp (a * z + b) * riemannProductWeighted191 z)
    {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s =
      (a + ∑' ρ : Zero190, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / s - 1 / (s - 1) - (1 / 2) * Complex.digamma (s / 2)
        + (1 / 2) * Complex.log (Real.pi : ℂ) := by
  have hsρ : ∀ ρ : Zero190, s ≠ (ρ : ℂ) := by
    intro ρ h
    apply hz
    rw [h]
    exact ρ.2.2.2
  have hG : Complex.Gamma (s / 2) ≠ 0 := Gamma_div_two_ne_zero195 h0 hz
  have hΞ : riemannXi181 s ≠ 0 := by
    intro h
    exact hz ((riemannXi181_eq_zero_iff_nontrivialZero189 s).mp h).2.2
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hP : (Real.pi : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  -- Step 1: `logDeriv ζ s = logDeriv` of the product formula at `s`.
  have hζF : logDeriv riemannZeta s =
      logDeriv (fun z : ℂ => 2 * riemannXi181 z * (Real.pi : ℂ) ^ (z / 2) /
        (z * (z - 1) * Complex.Gamma (z / 2))) s := by
    refine (logDeriv_congr_nhds ?_).self_of_nhds
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with z hz0 hz1
    exact zeta_eq195 hz0 hz1
  rw [hζF]
  -- Step 2: split the logarithmic derivative into its factors.
  have hnum : (fun z : ℂ => 2 * riemannXi181 z * (Real.pi : ℂ) ^ (z / 2)) s ≠ 0 := by
    show 2 * riemannXi181 s * (Real.pi : ℂ) ^ (s / 2) ≠ 0
    exact mul_ne_zero (mul_ne_zero (by norm_num) hΞ) hP
  have hden : (fun z : ℂ => z * (z - 1) * Complex.Gamma (z / 2)) s ≠ 0 := by
    show s * (s - 1) * Complex.Gamma (s / 2) ≠ 0
    exact mul_ne_zero (mul_ne_zero h0 hs1) hG
  have hnum2 : (fun z : ℂ => 2 * riemannXi181 z) s ≠ 0 := by
    show 2 * riemannXi181 s ≠ 0
    exact mul_ne_zero (by norm_num) hΞ
  have hden2 : (fun z : ℂ => z * (z - 1)) s ≠ 0 := by
    show s * (s - 1) ≠ 0
    exact mul_ne_zero h0 hs1
  -- differentiability of the factors (not found by `fun_prop` for `Ξ`)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpole : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm
    exact hG ((Complex.Gamma_eq_zero_iff _).mpr ⟨m, hm⟩)
  have hdΓ : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hpole).comp s (by fun_prop)
  have hdcpow : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (z / 2)) s :=
    (differentiableAt_id.const_cpow (Or.inl hπ)).comp s (by fun_prop)
  have hdΞ : DifferentiableAt ℂ riemannXi181 s := differentiable_riemannXi181 s
  rw [logDeriv_div_lambda195 (f := fun z : ℂ => 2 * riemannXi181 z * (Real.pi : ℂ) ^ (z / 2))
    (g := fun z : ℂ => z * (z - 1) * Complex.Gamma (z / 2)) (x := s) hnum hden
    ((hdΞ.const_mul 2).mul hdcpow) (((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z * (z - 1)) s)).mul hdΓ)]
  rw [logDeriv_mul_lambda195 (f := fun z : ℂ => 2 * riemannXi181 z)
    (g := fun z : ℂ => (Real.pi : ℂ) ^ (z / 2)) (x := s) hnum2 hP (hdΞ.const_mul 2) hdcpow]
  rw [logDeriv_mul_lambda195 (f := fun z : ℂ => z * (z - 1))
    (g := fun z : ℂ => Complex.Gamma (z / 2)) (x := s) hden2 hG (by fun_prop) hdΓ]
  rw [logDeriv_mul_lambda195 (f := fun z : ℂ => z) (g := fun z : ℂ => z - 1) (x := s)
    h0 hs1 (by fun_prop) (by fun_prop)]
  -- Step 3: evaluate each elementary logarithmic derivative.
  rw [logDeriv_cpow_div_two195, logDeriv_Gamma_div_two195 hG]
  rw [show logDeriv (fun z : ℂ => z) s = 1 / s from logDeriv_id s]
  rw [logDeriv_sub_one195]
  rw [show logDeriv (fun z : ℂ => 2 * riemannXi181 z) s = logDeriv riemannXi181 s from
    logDeriv_const_mul s 2 (by norm_num)]
  rw [logDeriv_riemannXi181_eq195 hab hsρ]
  ring

/-- **Existential form of the headline:** there are `a b : ℂ` with
`Ξ = e^{az+b} · P_w` (Phase 194) and the logarithmic-derivative identity of
`logDeriv_riemannZeta_eq195`. -/
theorem exists_logDeriv_riemannZeta_eq195 :
    ∃ a _b : ℂ, ∀ s : ℂ, s ≠ 0 → s ≠ 1 → riemannZeta s ≠ 0 →
      logDeriv riemannZeta s =
        (a + ∑' ρ : Zero190, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)))
          - 1 / s - 1 / (s - 1) - (1 / 2) * Complex.digamma (s / 2)
          + (1 / 2) * Complex.log (Real.pi : ℂ) := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  exact ⟨a, b, fun s h0 h1 hz => logDeriv_riemannZeta_eq195 hab h0 h1 hz⟩

/-- **Summability of the zero sum in the logarithmic derivative:** for every `z`,
`Σ_ρ w(ρ)(1/(z-ρ) + 1/ρ)` is absolutely summable. Far out, `‖ρ‖ ≥ 2‖z‖` gives
`‖1/(z-ρ) + 1/ρ‖ = ‖z‖/(‖z-ρ‖‖ρ‖) ≤ 2‖z‖/‖ρ‖²`, and `Σ w(ρ)/‖ρ‖²` converges (Phase 191). -/
theorem summable_logDeriv_weight195 (z : ℂ) :
    Summable fun ρ : Zero190 =>
      (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
  refine Summable.of_norm_bounded_eventually
    (g := fun ρ : Zero190 => 2 * ‖z‖ * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) ?_ ?_
  · exact summable_weightDivNormSq.mul_left _
  · have hfin : ({ρ : Zero190 | ‖(ρ : ℂ)‖ < 2 * ‖z‖}).Finite := by
      have hsub : Subtype.val '' {ρ : Zero190 | ‖(ρ : ℂ)‖ < 2 * ‖z‖} ⊆
          (finite_zeroSet182 (2 * ‖z‖)).toFinset := by
        rintro w ⟨ρ, hρ, rfl⟩
        refine (finite_zeroSet182 (2 * ‖z‖)).mem_toFinset.mpr
          ⟨ρ.2.1, ρ.2.2.1, ?_, ρ.2.2.2⟩
        calc |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
          _ ≤ 2 * ‖z‖ := le_of_lt hρ
      exact Set.Finite.of_finite_image
        ((finite_zeroSet182 (2 * ‖z‖)).toFinset.finite_toSet.subset hsub)
        Subtype.val_injective.injOn
    have hev : ∀ᶠ ρ : Zero190 in cofinite, 2 * ‖z‖ ≤ ‖(ρ : ℂ)‖ := by
      rw [Filter.eventually_cofinite]
      simpa only [not_le] using hfin
    filter_upwards [hev] with ρ hρ
    have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
    have hzρ : z ≠ (ρ : ℂ) := by
      intro hzρ
      have h2 : 2 * ‖z‖ ≤ ‖z‖ := by
        rw [hzρ] at hρ ⊢
        exact hρ
      have hz0 : z = 0 := norm_le_zero_iff.mp (by linarith)
      exact hρ0 (by rw [← hzρ, hz0])
    have hzρ0 : z - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hzρ
    have hgeom : ‖(ρ : ℂ)‖ / 2 ≤ ‖z - (ρ : ℂ)‖ := by
      have h := norm_sub_norm_le (ρ : ℂ) z
      rw [norm_sub_rev] at h
      linarith
    have hident : 1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ) =
        z / ((z - (ρ : ℂ)) * (ρ : ℂ)) := by
      field_simp [hzρ0, hρ0]
      ring
    have hden : (‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖ ≤ ‖z - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖ :=
      mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
    have hpos : 0 < (‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖ := by
      have h := norm_pos_iff.mpr hρ0
      positivity
    calc ‖(weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        = (weight190 ρ : ℝ) * (‖z‖ / (‖z - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
          rw [hident, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
      _ ≤ (weight190 ρ : ℝ) * (‖z‖ / ((‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖)) := by
          have hw : (0 : ℝ) ≤ (weight190 ρ : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (norm_nonneg _) hpos hden) hw
      _ = 2 * ‖z‖ * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
          have h : ‖(ρ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hρ0
          field_simp

/-- **Principal-part form at a zero.** Separating the term `ρ₀` in the zero sum:
`ζ'/ζ z = w(ρ₀)(1/(z-ρ₀) + 1/ρ₀) + rest`, where `rest` is the headline identity with
the `ρ₀` summand removed (`Summable.tsum_eq_add_tsum_ite`). -/
theorem logDeriv_riemannZeta_eq_principal195 {a b : ℂ}
    (hab : ∀ z, riemannXi181 z = Complex.exp (a * z + b) * riemannProductWeighted191 z)
    {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hz : riemannZeta z ≠ 0) (ρ₀ : Zero190) :
    logDeriv riemannZeta z =
      (weight190 ρ₀ : ℂ) * (1 / (z - (ρ₀ : ℂ)) + 1 / (ρ₀ : ℂ))
        + ((a + ∑' ρ : Zero190, if ρ = ρ₀ then 0 else
              (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)))
          - 1 / z - 1 / (z - 1) - (1 / 2) * Complex.digamma (z / 2)
          + (1 / 2) * Complex.log (Real.pi : ℂ)) := by
  classical
  have hsum := summable_logDeriv_weight195 z
  have hsplit := hsum.tsum_eq_add_tsum_ite ρ₀
  rw [logDeriv_riemannZeta_eq195 hab h0 h1 hz]
  rw [hsplit]
  ring

end

end ProofGen.Erdos479
