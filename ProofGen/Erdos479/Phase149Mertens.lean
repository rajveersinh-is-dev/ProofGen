module

public import ProofGen.Erdos479.Phase148CentralTypeII
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Erdős Problem 479: Phase 149 — Quantitative Mertens input `M(x) = o(x)`

Phase 148 proved the dyadic Type-II bound assuming an input bound
`|M_Q(d)| ≤ E(d)` (`typeII_central_bound_of_mertens_input`), with the
trivial bound `E(d) = Q/d` losing a factor `≈ Q·log Q`. This file
supplies the Mertens input `M(x) = o(x)` unconditionally, from
Mathlib's prime number theorem (`Chebyshev.tendsto_psi_div_atTop`,
`Mathlib/NumberTheory/LSeries/WeakPNT.lean`), via the
Wiener–Ikehara route applied to the nonnegative parts of `μ`:

* `μ± n = (sqfInd n ± μ n)/2 ≥ 0`, where `sqfInd` is the
  squarefree indicator and `μ±` are the positive/negative parts of
  `μ` (so `μ = μ+ − μ−` pointwise).
* On `Re s > 1`, `L(s, μ±) = ½(ζ(s)/ζ(2s) ± 1/ζ(s))`: the squarefree
  Dirichlet series is `ζ(s)/ζ(2s)` by the Euler product
  (`LSeries_sqfInd`), and `L(s, μ) = 1/ζ(s)` by
  `LSeries_one_mul_Lseries_moebius`.
* Both series have the same residue `A = 3/π²` at `s = 1`
  (`ζ(2) = π²/6`), and `L(s, μ±) − A/(s−1)` extends continuously to
  `Re s ≥ 1` (`continuousOn_G±`): this uses
  `riemannZeta_ne_zero_of_one_le_re` for `1/ζ`, the pole extension
  `tendsto_riemannZeta_sub_one_div` for `ζ(s) − 1/(s−1)`, and a
  slope (difference-quotient) extension for
  `(1/ζ(2s) − 1/ζ(2))/(s−1)`.
* `WienerIkehara.tendsto_sum_div` applied to `μ±` (both nonnegative
  with the same residue) and subtracted gives `M(x) = o(x)`
  (`tendsto_mertensReal_div_atTop`), hence the `ε`-form
  (`mertensReal_abs_le_of'`), which plugs into Phase 148's
  conditional assembly on the head `Q/d ≥ X₀(ε)` of the `d`-sum
  (`typeII_central_bound_epsilon`), with the trivial bound kept on
  the tail. The resulting merged bound is stated precisely in
  `typeII_splitSum_le`: the `MN` coefficient improves from
  `Q·log Q` to `ε·Q·log Q + X₀(ε)·Q`; the sharp `(MN + Q²)` target
  does **not** follow from `M(x) = o(x)` through the Phase 148
  assembly alone (see the header of Phase 148) and is not claimed.

Also proved here (the classical finite identities, recorded for
reference and reuse): `sum_moebius_floor_eq_one`
(`∑_{d≤N} μ(d)⌊N/d⌋ = 1`) and `sum_moebius_log_floor_eq_neg_psi`
(`∑_{d≤N} μ(d)(log d)⌊N/d⌋ = −ψ(N)`).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology LSeries.notation

/-- Real-valued summatory Möbius function `M(N) = ∑_{k≤N} μ(k)`.
Related to Phase 148's `mertensSum Q d = ∑_{k≤Q/d} μ(k)` by
`mertensReal_eq_mertensSum` (`d = 1`) and
`norm_mertensSum_eq_abs_mertensReal` (general `d`). -/
noncomputable def mertensReal (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius k : ℤ) : ℝ)

/-- Squarefree indicator (real-valued). -/
noncomputable def sqfInd (n : ℕ) : ℝ :=
  if Squarefree n then 1 else 0

/-- Möbius function, real-valued. -/
noncomputable def muReal (n : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℝ)

/-- Positive part of `μ`: `μ+ n = (sqfInd n + μ n)/2`, which is `1`
if `μ n = 1` and `0` otherwise. -/
noncomputable def muPlus (n : ℕ) : ℝ :=
  (sqfInd n + muReal n) / 2

/-- Negative part of `μ`: `μ− n = (sqfInd n − μ n)/2`, which is `1`
if `μ n = −1` and `0` otherwise. -/
noncomputable def muMinus (n : ℕ) : ℝ :=
  (sqfInd n - muReal n) / 2

/-- `0` is not squarefree (as a natural number, `2·2 ∣ 0`). -/
theorem not_squarefree_zero : ¬ Squarefree (0 : ℕ) := by
  intro h
  have h2 := h 2 (dvd_zero _)
  simp at h2

theorem sqfInd_apply (n : ℕ) :
    sqfInd n = if Squarefree n then (1 : ℝ) else 0 := rfl

theorem sqfInd_nonneg (n : ℕ) : 0 ≤ sqfInd n := by
  rw [sqfInd_apply]; split_ifs <;> norm_num

theorem sqfInd_le_one (n : ℕ) : sqfInd n ≤ 1 := by
  rw [sqfInd_apply]; split_ifs <;> norm_num

theorem sqfInd_zero : sqfInd 0 = 0 := by
  rw [sqfInd_apply, ite_eq_right not_squarefree_zero]

theorem muReal_zero : muReal 0 = 0 := by
  rw [muReal, ArithmeticFunction.moebius_eq_zero_of_not_squarefree not_squarefree_zero]
  simp

theorem muReal_eq_zero_of_not_squarefree {n : ℕ} (h : ¬ Squarefree n) : muReal n = 0 := by
  rw [muReal, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

theorem sqfInd_eq_one_of_muReal_ne_zero {n : ℕ} (h : muReal n ≠ 0) : sqfInd n = 1 := by
  have hμ : ArithmeticFunction.moebius n ≠ 0 := by
    intro hz
    apply h
    rw [muReal, hz]; simp
  rw [sqfInd_apply, ite_eq_left (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ)]

theorem abs_muReal_le_one (n : ℕ) : |muReal n| ≤ 1 := by
  rw [muReal, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

theorem muPlus_nonneg (n : ℕ) : 0 ≤ muPlus n := by
  rw [muPlus]
  by_cases hsq : Squarefree n
  · have h1 : sqfInd n = 1 := by rw [sqfInd_apply, ite_eq_left hsq]
    have h2 : -1 ≤ muReal n := neg_le_of_abs_le (abs_muReal_le_one n)
    rw [h1]; linarith
  · have h1 : sqfInd n = 0 := by rw [sqfInd_apply, ite_eq_right hsq]
    rw [h1, muReal_eq_zero_of_not_squarefree hsq]; norm_num

theorem muMinus_nonneg (n : ℕ) : 0 ≤ muMinus n := by
  rw [muMinus]
  by_cases hsq : Squarefree n
  · have h1 : sqfInd n = 1 := by rw [sqfInd_apply, ite_eq_left hsq]
    have h2 : muReal n ≤ 1 := le_of_abs_le (abs_muReal_le_one n)
    rw [h1]; linarith
  · have h1 : sqfInd n = 0 := by rw [sqfInd_apply, ite_eq_right hsq]
    rw [h1, muReal_eq_zero_of_not_squarefree hsq]; norm_num

theorem muPlus_le_one (n : ℕ) : muPlus n ≤ 1 := by
  rw [muPlus]
  have h1 := sqfInd_le_one n
  have h2 : muReal n ≤ 1 := le_of_abs_le (abs_muReal_le_one n)
  linarith

theorem muMinus_le_one (n : ℕ) : muMinus n ≤ 1 := by
  rw [muMinus]
  have h1 := sqfInd_le_one n
  have h2 : -1 ≤ muReal n := neg_le_of_abs_le (abs_muReal_le_one n)
  linarith

theorem muPlus_sub_muMinus (n : ℕ) : muPlus n - muMinus n = muReal n := by
  rw [muPlus, muMinus]; ring

theorem muPlus_zero : muPlus 0 = 0 := by
  rw [muPlus, sqfInd_zero, muReal_zero]; norm_num

theorem muMinus_zero : muMinus 0 = 0 := by
  rw [muMinus, sqfInd_zero, muReal_zero]; norm_num

/-- Phase 148's `mertensSum N 1` is `mertensReal N` (cast to ℝ). -/
theorem mertensReal_eq_mertensSum (N : ℕ) :
    mertensReal N = ((mertensSum N 1 : ℤ) : ℝ) := by
  rw [mertensReal, mertensSum, Nat.div_one]
  push_cast
  rfl

/-- The complex norm in Phase 148's consumer is `|mertensReal (Q/d)|`. -/
theorem norm_mertensSum_eq_abs_mertensReal (Q d : ℕ) :
    ‖((mertensSum Q d : ℤ) : ℂ)‖ = |mertensReal (Q / d)| := by
  have hz : ((mertensSum Q d : ℤ) : ℝ) = mertensReal (Q / d) := by
    rw [mertensReal, mertensSum]
    push_cast
    rfl
  rw [Complex.norm_intCast, ← hz]

/-- Trivial bound `|M(N)| ≤ N`. -/
theorem abs_mertensReal_le (N : ℕ) : |mertensReal N| ≤ (N : ℝ) := by
  rw [mertensReal]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ k ∈ Finset.Icc 1 N, |((ArithmeticFunction.moebius k : ℤ) : ℝ)|)
      ≤ ∑ _k ∈ Finset.Icc 1 N, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => abs_muReal_le_one k
    _ = (N : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]; simp

/-- Sum of `μ` over the divisors of `n` (in ℤ): `1` if `n = 1`, else `0`.
From `ArithmeticFunction.moebius_mul_coe_zeta` (`μ * ζ = 1`) via
`ArithmeticFunction.coe_mul_zeta_apply`. -/
theorem sum_divisors_moebius_int (n : ℕ) :
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) =
      if n = 1 then (1 : ℤ) else 0 := by
  have h : ((ArithmeticFunction.moebius *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) : ArithmeticFunction ℤ) n) =
      (1 : ArithmeticFunction ℤ) n := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [h]
  by_cases hn : n = 1
  · simp [hn]
  · simp [hn]

/-- **Finite Mertens identity:** `∑_{d≤N} μ(d)·⌊N/d⌋ = 1` for `N ≥ 1`
(in ℤ), by Phase 148's divisor-sum swap
`sum_Icc_divisors_eq_sum_Icc_div` and `sum_divisors_moebius_int`. -/
theorem sum_moebius_floor_eq_one {N : ℕ} (hN : 0 < N) :
    (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d * ((N / d : ℕ) : ℤ)) = 1 := by
  have hswap := sum_Icc_divisors_eq_sum_Icc_div
    (fun d _k => ArithmeticFunction.moebius d) N
  have hL : (∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors, ArithmeticFunction.moebius d) = 1 := by
    have hterm : ∀ q ∈ Finset.Icc 1 N,
        (∑ d ∈ q.divisors, ArithmeticFunction.moebius d) = if q = 1 then (1 : ℤ) else 0 :=
      fun q _ => sum_divisors_moebius_int q
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h1mem
      exact (h1mem (Finset.mem_Icc.mpr ⟨le_refl 1, hN⟩)).elim
  rw [hL] at hswap
  calc (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d * ((N / d : ℕ) : ℤ))
      = ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), ArithmeticFunction.moebius d := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_const, Nat.card_Icc]
        simp [mul_comm]
    _ = 1 := hswap.symm

/-- **Finite Mertens identity (real form):**
`∑_{d≤N} μ(d)·⌊N/d⌋ = 1` for `N ≥ 1`. -/
theorem sum_muReal_floor_eq_one {N : ℕ} (hN : 0 < N) :
    (∑ d ∈ Finset.Icc 1 N, muReal d * ((N / d : ℕ) : ℝ)) = 1 := by
  have h := sum_moebius_floor_eq_one (N := N) hN
  calc (∑ d ∈ Finset.Icc 1 N, muReal d * ((N / d : ℕ) : ℝ))
      = ∑ d ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius d * ((N / d : ℕ) : ℤ) : ℤ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [muReal, Int.cast_mul, Int.cast_natCast]
    _ = ((∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d *
          ((N / d : ℕ) : ℤ) : ℤ) : ℝ) := by rw [Int.cast_sum]
    _ = 1 := by exact_mod_cast h

/-- `Chebyshev.psi (N:ℝ)` as a sum over `Icc 1 N` of `Λ`. -/
theorem psi_natCast_eq_sum_Icc (N : ℕ) :
    Chebyshev.psi (N : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hins : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hins, Finset.sum_insert (by simp)]
  simp [ArithmeticFunction.vonMangoldt_apply]

/-- **ψ identity:** `∑_{d≤N} μ(d)(log d)⌊N/d⌋ = −ψ(N)`, from the
divisor-sum swap and `ArithmeticFunction.sum_moebius_mul_log_eq`
(`∑_{d|n} μ(d) log d = −Λ n`). -/
theorem sum_muReal_log_floor_eq_neg_psi (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, muReal d * Real.log (d : ℝ) * ((N / d : ℕ) : ℝ)) =
      -Chebyshev.psi (N : ℝ) := by
  have hswap := sum_Icc_divisors_eq_sum_Icc_div
    (fun d _k => muReal d * Real.log (d : ℝ)) N
  have hL : (∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors,
      muReal d * Real.log (d : ℝ)) =
      -∑ q ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt q := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := q)
    rw [← h]
    apply Finset.sum_congr rfl
    intro d _
    simp only [muReal, ArithmeticFunction.log_apply]
  calc (∑ d ∈ Finset.Icc 1 N, muReal d * Real.log (d : ℝ) * ((N / d : ℕ) : ℝ))
      = ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d),
          muReal d * Real.log (d : ℝ) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_const, Nat.card_Icc]
        simp
        ring
    _ = ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors,
          muReal d * Real.log (d : ℝ) := hswap.symm
    _ = -∑ q ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt q := hL
    _ = -Chebyshev.psi (N : ℝ) := by rw [psi_natCast_eq_sum_Icc]

/-- Squarefree indicator, complex-valued. -/
noncomputable def sqfIndC (n : ℕ) : ℂ :=
  if Squarefree n then 1 else 0

theorem sqfIndC_zero : sqfIndC 0 = 0 := by
  rw [sqfIndC, ite_eq_right not_squarefree_zero]

theorem sqfIndC_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    sqfIndC (m * n) = sqfIndC m * sqfIndC n := by
  simp only [sqfIndC, Nat.squarefree_mul h]
  split_ifs <;> simp_all

theorem sqfIndC_eq_coe_sqfInd (n : ℕ) : sqfIndC n = ((sqfInd n : ℝ) : ℂ) := by
  rw [sqfIndC, sqfInd_apply]
  split_ifs <;> simp

/-- The local Euler factor of the squarefree series at a prime:
`∑'_e term sqfIndC s (p^e) = 1 + p^{-s}` (only `e = 0, 1` contribute,
since `p^e` is not squarefree for `e ≥ 2`). -/
theorem tsum_term_sqfIndC_prime_pow {s : ℂ} {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, LSeries.term sqfIndC s (p ^ e)) = 1 + (p : ℂ) ^ (-s) := by
  have hnotsqf : ∀ e : ℕ, 2 ≤ e → ¬ Squarefree (p ^ e) := by
    intro e he hsq
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    apply hsq p hp
    have h2 : p ^ 2 ∣ p ^ e := pow_dvd_pow p he
    rw [pow_two] at h2
    exact h2
  rw [tsum_eq_sum (s := Finset.range 2) ?_]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : LSeries.term sqfIndC s (p ^ 0) = 1 := by
      simp [sqfIndC, LSeries.term_of_ne_zero]
    have h1 : LSeries.term sqfIndC s (p ^ 1) = (p : ℂ) ^ (-s) := by
      rw [pow_one, LSeries.term_of_ne_zero hp.pos.ne']
      simp [sqfIndC, hp.squarefree, Complex.cpow_neg]
    rw [h0, h1]
  · intro e he
    rw [Finset.mem_range] at he
    have he2 : 2 ≤ e := by omega
    have h1 : sqfIndC (p ^ e) = 0 := by
      rw [sqfIndC, ite_eq_right (hnotsqf e he2)]
    rw [LSeries.term_def₀ sqfIndC_zero, h1, zero_mul]

/-- **Squarefree Dirichlet series:** for `Re s > 1`,
`L(s, sqfInd) = ζ(s)/ζ(2s)`, by the Euler product
(`EulerProduct.eulerProduct_hasProd`) at `s` and `2s`. -/
theorem LSeries_sqfIndC {s : ℂ} (hs : 1 < s.re) :
    LSeries sqfIndC s = riemannZeta s / riemannZeta (2 * s) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
  have hs2 : 1 < (2 * s).re := by simp [Complex.mul_re]; linarith
  -- The Euler product for the squarefree series.
  have hf1 : LSeries.term sqfIndC s 1 = 1 := by
    simp [sqfIndC, LSeries.term_of_ne_zero]
  have hf0 : LSeries.term sqfIndC s 0 = 0 := LSeries.term_zero _ _
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      LSeries.term sqfIndC s (m * n) =
        LSeries.term sqfIndC s m * LSeries.term sqfIndC s n := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [LSeries.term_zero]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_zero]
    have hcast : ((m * n : ℕ) : ℂ) ^ s = (m : ℂ) ^ s * (n : ℂ) ^ s := by
      rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg]
    rw [LSeries.term_of_ne_zero (mul_ne_zero hm0 hn0),
      LSeries.term_of_ne_zero hm0, LSeries.term_of_ne_zero hn0,
      sqfIndC_mul_of_coprime hcop, hcast, div_mul_div_comm]
  have hsum : Summable (fun n => ‖LSeries.term sqfIndC s n‖) := by
    refine (summable_riemannZetaSummand hs).of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => ?_)
    have hterm : LSeries.term sqfIndC s n = sqfIndC n * (n : ℂ) ^ (-s) :=
      LSeries.term_def₀ sqfIndC_zero s n
    rw [hterm, norm_mul]
    have hle : ‖sqfIndC n‖ ≤ 1 := by
      rw [sqfIndC]; split_ifs <;> simp
    have hnn : (0 : ℝ) ≤ ‖(n : ℂ) ^ (-s)‖ := norm_nonneg _
    refine (mul_le_mul_of_nonneg_right hle hnn).trans_eq ?_
    simp [riemannZetaSummandHom]
  have hEuler := EulerProduct.eulerProduct_hasProd hf1 hmul hsum hf0
  -- The same product computed from the zeta Euler products at `s` and `2s`.
  have hfactor : ∀ p : Nat.Primes,
      (∑' e : ℕ, LSeries.term sqfIndC s ((p : ℕ) ^ e)) =
        (1 - (p : ℂ) ^ (-s))⁻¹ / (1 - (p : ℂ) ^ (-(2 * s)))⁻¹ := by
    intro p
    rw [tsum_term_sqfIndC_prime_pow p.prop]
    have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.prop.pos.ne'
    have hsq : (p : ℂ) ^ (-(2 * s)) = (p : ℂ) ^ (-s) * (p : ℂ) ^ (-s) := by
      rw [show -(2 * s) = (-s) + (-s) by ring, Complex.cpow_add _ _ hp0]
    have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_re_ne_zero _
        (by rw [Complex.neg_re]; exact neg_ne_zero.mpr (by linarith) : (-s).re ≠ 0)]
      simp only [Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast p.prop.one_lt) (by linarith)
    have hu1 : (p : ℂ) ^ (-s) ≠ 1 := by
      intro h
      rw [h, norm_one] at hnorm
      exact lt_irrefl _ hnorm
    rw [hsq]
    field_simp [sub_ne_zero.mpr hu1]
    ring
  have hprod := HasProd.congr_fun
    ((riemannZeta_eulerProduct_hasProd hs).div₀
      (riemannZeta_eulerProduct_hasProd hs2)
      (riemannZeta_ne_zero_of_one_lt_re hs2)) (fun p => hfactor p)
  have huniq := HasProd.unique hEuler hprod
  rw [← huniq]
  rfl

/-- **Möbius Dirichlet series:** for `Re s > 1`,
`L(s, μ) = 1/ζ(s)`, from `LSeries_one_mul_Lseries_moebius`. -/
theorem LSeries_muC {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s =
      (riemannZeta s)⁻¹ := by
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  have hcongr : LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s =
      LSeries ↗ArithmeticFunction.moebius s := by
    apply LSeries_congr _ s
    intro n _
    simp
  rw [hcongr]
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h)

/-- The residue constant `A = 3/π²` shared by `μ+` and `μ−`. -/
noncomputable def mertensA : ℝ := 3 / Real.pi ^ 2

/-- Continuous extension of `s ↦ (ζ(2s))⁻¹` (no singularity on
`Re s ≥ 1`, since `Re(2s) ≥ 2`). -/
noncomputable def invZeta2 (s : ℂ) : ℂ := (riemannZeta (2 * s))⁻¹

/-- Continuous extension of `s ↦ ζ(s) − 1/(s−1)` to `Re s ≥ 1`,
with value `γ` at `s = 1` (`tendsto_riemannZeta_sub_one_div`). -/
noncomputable def zetaSubPole (s : ℂ) : ℂ :=
  Function.update (fun s => riemannZeta s - 1 / (s - 1)) 1
    ((Real.eulerMascheroniConstant : ℝ) : ℂ) s

/-- Continuous extension of the slope
`s ↦ ((ζ(2s))⁻¹ − (ζ(2))⁻¹)/(s−1)` to `Re s ≥ 1`, with value
`deriv invZeta2 1` at `s = 1` (`HasDerivAt.continuousAt_div`). -/
noncomputable def slopeInvZeta2 (s : ℂ) : ℂ :=
  Function.update (fun s => (invZeta2 s - invZeta2 1) / (s - 1)) 1 (deriv invZeta2 1) s

/-- Continuous extension of `s ↦ (ζ s)⁻¹` to `Re s ≥ 1`, with value
`0` at `s = 1` (the junk value `ζ 1 ≠ 0` in Mathlib, so the plain
inverse is discontinuous there), since `(s−1)ζ(s) → 1`. -/
noncomputable def invZeta (s : ℂ) : ℂ :=
  Function.update (fun s => (riemannZeta s)⁻¹) 1 0 s

theorem two_mul_re_ge_two {s : ℂ} (hs : 1 ≤ s.re) : 2 ≤ (2 * s).re := by
  simp [Complex.mul_re]
  linarith

theorem invZeta2_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : invZeta2 s ≠ 0 := by
  intro hzero
  exact riemannZeta_ne_zero_of_one_le_re
    (le_trans (by norm_num : (1 : ℝ) ≤ 2) (two_mul_re_ge_two hs)) (inv_eq_zero.mp hzero)

theorem differentiableAt_invZeta2 {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ invZeta2 s := by
  have h21 : (2 : ℂ) * s ≠ 1 := by
    intro h
    have hre := two_mul_re_ge_two hs
    rw [h] at hre
    simp at hre
  have hne : riemannZeta (2 * s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re
      (le_trans (by norm_num : (1 : ℝ) ≤ 2) (two_mul_re_ge_two hs))
  have hdiff : DifferentiableAt ℂ (fun s => riemannZeta (2 * s)) s :=
    (differentiableAt_riemannZeta h21).comp s
      (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 2 * s) s)
  exact hdiff.inv hne

theorem continuousAt_invZeta2 {s : ℂ} (hs : 1 ≤ s.re) : ContinuousAt invZeta2 s :=
  (differentiableAt_invZeta2 hs).continuousAt

theorem continuousOn_zetaSubPole :
    ContinuousOn zetaSubPole {s : ℂ | 1 ≤ s.re} := by
  intro s hs
  by_cases hs1 : s = 1
  · subst hs1
    show ContinuousWithinAt (Function.update (fun s => riemannZeta s - 1 / (s - 1)) 1
      ((Real.eulerMascheroniConstant : ℝ) : ℂ)) _ _
    exact (continuousAt_update_same.mpr tendsto_riemannZeta_sub_one_div).continuousWithinAt
  · have hcont : ContinuousAt (fun s : ℂ => riemannZeta s - 1 / (s - 1)) s :=
      (differentiableAt_riemannZeta hs1).continuousAt.sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.mpr hs1))
    have hev : (fun s : ℂ => riemannZeta s - 1 / (s - 1)) =ᶠ[𝓝 s] zetaSubPole := by
      filter_upwards [eventually_ne_nhds hs1] with t ht
      show riemannZeta t - 1 / (t - 1) =
        Function.update (fun s => riemannZeta s - 1 / (s - 1)) 1
          ((Real.eulerMascheroniConstant : ℝ) : ℂ) t
      rw [Function.update_of_ne ht]
    exact (hcont.congr hev).continuousWithinAt

theorem continuousOn_slopeInvZeta2 :
    ContinuousOn slopeInvZeta2 {s : ℂ | 1 ≤ s.re} := by
  intro s hs
  by_cases hs1 : s = 1
  · subst hs1
    show ContinuousWithinAt (Function.update
      (fun s => (invZeta2 s - invZeta2 1) / (s - 1)) 1 (deriv invZeta2 1)) _ _
    exact ((differentiableAt_invZeta2 hs).hasDerivAt.continuousAt_div).continuousWithinAt
  · have hcont : ContinuousAt (fun s : ℂ => (invZeta2 s - invZeta2 1) / (s - 1)) s :=
      ((continuousAt_invZeta2 hs).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hs1)
    have hev : (fun s : ℂ => (invZeta2 s - invZeta2 1) / (s - 1)) =ᶠ[𝓝 s]
        slopeInvZeta2 := by
      filter_upwards [eventually_ne_nhds hs1] with t ht
      show (invZeta2 t - invZeta2 1) / (t - 1) =
        Function.update (fun s => (invZeta2 s - invZeta2 1) / (s - 1)) 1
          (deriv invZeta2 1) t
      rw [Function.update_of_ne ht]
    exact (hcont.congr hev).continuousWithinAt

theorem tendsto_inv_riemannZeta_nhdsNE_one :
    Tendsto (fun s : ℂ => (riemannZeta s)⁻¹) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
  have heq : (fun s : ℂ => (s - 1) / ((s - 1) * riemannZeta s)) =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun s : ℂ => (riemannZeta s)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with s hs1
    rw [Set.mem_compl_singleton_iff] at hs1
    by_cases hζ : riemannZeta s = 0
    · simp [hζ]
    · rw [div_eq_iff (mul_ne_zero (sub_ne_zero.mpr hs1) hζ)]
      field_simp [hζ, sub_ne_zero.mpr hs1]
  have hnum : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℂ => s - 1) 1 :=
      continuousAt_id.sub continuousAt_const
    simpa using hcont.mono_left nhdsWithin_le_nhds
  have hRHS : Tendsto (fun s : ℂ => (s - 1) / ((s - 1) * riemannZeta s))
      (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hdiv := hnum.div riemannZeta_residue_one one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  exact hRHS.congr' heq

theorem continuousOn_invZeta :
    ContinuousOn invZeta {s : ℂ | 1 ≤ s.re} := by
  intro s hs
  by_cases hs1 : s = 1
  · subst hs1
    show ContinuousWithinAt (Function.update (fun s => (riemannZeta s)⁻¹) 1 0) _ _
    exact (continuousAt_update_same.mpr tendsto_inv_riemannZeta_nhdsNE_one).continuousWithinAt
  · have hcont : ContinuousAt (fun s : ℂ => (riemannZeta s)⁻¹) s :=
      ((differentiableAt_riemannZeta hs1).inv
        (riemannZeta_ne_zero_of_one_le_re hs)).continuousAt
    have hev : (fun s : ℂ => (riemannZeta s)⁻¹) =ᶠ[𝓝 s] invZeta := by
      filter_upwards [eventually_ne_nhds hs1] with t ht
      show (riemannZeta t)⁻¹ = Function.update (fun s => (riemannZeta s)⁻¹) 1 0 t
      rw [Function.update_of_ne ht]
    exact (hcont.congr hev).continuousWithinAt

theorem continuousOn_invZeta2 :
    ContinuousOn invZeta2 {s : ℂ | 1 ≤ s.re} :=
  fun _s hs => (continuousAt_invZeta2 hs).continuousWithinAt

/-- The continuous extension `G+` of `L(s, μ+) − A/(s−1)` to `Re s ≥ 1`:
`G+(s) = ½(ζ(s)/ζ(2s) − (1/ζ(2))/(s−1) + 1/ζ(s))` for `s ≠ 1`, written
with the pole/slope extensions above (the two `1/(s−1)·ζ(2s)⁻¹` terms
cancel). -/
noncomputable def mertensGplus (s : ℂ) : ℂ :=
  ((zetaSubPole s * invZeta2 s + slopeInvZeta2 s) + invZeta s) / 2

/-- The continuous extension `G−` of `L(s, μ−) − A/(s−1)` to `Re s ≥ 1`. -/
noncomputable def mertensGminus (s : ℂ) : ℂ :=
  ((zetaSubPole s * invZeta2 s + slopeInvZeta2 s) - invZeta s) / 2

theorem continuousOn_mertensGplus :
    ContinuousOn mertensGplus {s : ℂ | 1 ≤ s.re} :=
  (((continuousOn_zetaSubPole.mul continuousOn_invZeta2).add
    continuousOn_slopeInvZeta2).add continuousOn_invZeta).div_const 2

theorem continuousOn_mertensGminus :
    ContinuousOn mertensGminus {s : ℂ | 1 ≤ s.re} :=
  (((continuousOn_zetaSubPole.mul continuousOn_invZeta2).add
    continuousOn_slopeInvZeta2).sub continuousOn_invZeta).div_const 2

theorem summable_norm_term_sqfIndC {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ‖LSeries.term sqfIndC s n‖) := by
  refine (summable_riemannZetaSummand hs).of_nonneg_of_le
    (fun n => norm_nonneg _) (fun n => ?_)
  rw [LSeries.term_def₀ sqfIndC_zero, norm_mul]
  have hle : ‖sqfIndC n‖ ≤ 1 := by
    rw [sqfIndC]; split_ifs <;> simp
  refine (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq ?_
  simp [riemannZetaSummandHom]

theorem LSeriesSummable_sqfIndC {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable sqfIndC s :=
  (summable_norm_term_sqfIndC hs).of_norm

theorem LSeries_muPlus {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗muPlus s =
      (riemannZeta s / riemannZeta (2 * s) + (riemannZeta s)⁻¹) / 2 := by
  have hL2 : LSeriesSummable (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hfun : (fun n => ((muPlus n : ℝ) : ℂ)) =
      (1 / 2 : ℂ) • (sqfIndC + fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) := by
    funext n
    rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, muPlus]
    push_cast [muReal]
    rw [← sqfIndC_eq_coe_sqfInd]
    ring
  calc LSeries ↗muPlus s
      = LSeries ((1 / 2 : ℂ) • (sqfIndC +
          fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ))) s := by rw [hfun]
    _ = (1 / 2 : ℂ) * (LSeries sqfIndC s +
          LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s) := by
        rw [LSeries_smul, LSeries_add (LSeriesSummable_sqfIndC hs) hL2]
    _ = (riemannZeta s / riemannZeta (2 * s) + (riemannZeta s)⁻¹) / 2 := by
        rw [LSeries_sqfIndC hs, LSeries_muC hs]; ring

theorem LSeries_muMinus {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗muMinus s =
      (riemannZeta s / riemannZeta (2 * s) - (riemannZeta s)⁻¹) / 2 := by
  have hL2 : LSeriesSummable (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hfun : (fun n => ((muMinus n : ℝ) : ℂ)) =
      (1 / 2 : ℂ) • (sqfIndC - fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) := by
    funext n
    rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, muMinus]
    push_cast [muReal]
    rw [← sqfIndC_eq_coe_sqfInd]
    ring
  calc LSeries ↗muMinus s
      = LSeries ((1 / 2 : ℂ) • (sqfIndC -
          fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ))) s := by rw [hfun]
    _ = (1 / 2 : ℂ) * (LSeries sqfIndC s -
          LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s) := by
        rw [LSeries_smul, LSeries_sub (LSeriesSummable_sqfIndC hs) hL2]
    _ = (riemannZeta s / riemannZeta (2 * s) - (riemannZeta s)⁻¹) / 2 := by
        rw [LSeries_sqfIndC hs, LSeries_muC hs]; ring

/-- `G+` agrees with `L(s, μ+) − A/(s−1)` on `Re s > 1`. -/
theorem eqOn_mertensGplus :
    Set.EqOn mertensGplus
      (fun s => LSeries ↗muPlus s - (mertensA : ℂ) / (s - 1)) {s : ℂ | 1 < s.re} := by
  intro s hs
  have hs' : 1 < s.re := hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs'
    exact lt_irrefl _ hs'
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs'
  have hζ2 : riemannZeta (2 * s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp [Complex.mul_re]; linarith)
  have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  show mertensGplus s = LSeries ↗muPlus s - (mertensA : ℂ) / (s - 1)
  rw [LSeries_muPlus hs']
  simp only [mertensGplus, zetaSubPole, slopeInvZeta2, invZeta, invZeta2, mertensA]
  rw [Function.update_of_ne hs1, Function.update_of_ne hs1, Function.update_of_ne hs1]
  simp only [mul_one]
  rw [riemannZeta_two]
  push_cast
  field_simp [hζ, hζ2, sub_ne_zero.mpr hs1, hπ]
  ring

/-- `G−` agrees with `L(s, μ−) − A/(s−1)` on `Re s > 1`. -/
theorem eqOn_mertensGminus :
    Set.EqOn mertensGminus
      (fun s => LSeries ↗muMinus s - (mertensA : ℂ) / (s - 1)) {s : ℂ | 1 < s.re} := by
  intro s hs
  have hs' : 1 < s.re := hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs'
    exact lt_irrefl _ hs'
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs'
  have hζ2 : riemannZeta (2 * s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp [Complex.mul_re]; linarith)
  have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  show mertensGminus s = LSeries ↗muMinus s - (mertensA : ℂ) / (s - 1)
  rw [LSeries_muMinus hs']
  simp only [mertensGminus, zetaSubPole, slopeInvZeta2, invZeta, invZeta2, mertensA]
  rw [Function.update_of_ne hs1, Function.update_of_ne hs1, Function.update_of_ne hs1]
  simp only [mul_one]
  rw [riemannZeta_two]
  push_cast
  field_simp [hζ, hζ2, sub_ne_zero.mpr hs1, hπ]
  ring

theorem sum_range_muPlus_le (n : ℕ) :
    (∑ i ∈ Finset.range n, muPlus i) ≤ 1 * (n : ℝ) := by
  calc (∑ i ∈ Finset.range n, muPlus i)
      ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => muPlus_le_one i
    _ = (n : ℝ) := by simp
    _ = 1 * (n : ℝ) := (one_mul _).symm

theorem sum_range_muMinus_le (n : ℕ) :
    (∑ i ∈ Finset.range n, muMinus i) ≤ 1 * (n : ℝ) := by
  calc (∑ i ∈ Finset.range n, muMinus i)
      ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => muMinus_le_one i
    _ = (n : ℝ) := by simp
    _ = 1 * (n : ℝ) := (one_mul _).symm

/-- Wiener–Ikehara for `μ+`: `(∑_{n≤x} μ+(n))/x → 3/π²`. -/
theorem tendsto_muPlus_sum_div :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, muPlus n) / x) atTop
      (𝓝 mertensA) :=
  WienerIkehara.tendsto_sum_div (f := muPlus) (C := 1) (A := mertensA)
    (G := mertensGplus) sum_range_muPlus_le continuousOn_mertensGplus
    eqOn_mertensGplus (fun n => muPlus_nonneg n)

/-- Wiener–Ikehara for `μ−`: `(∑_{n≤x} μ−(n))/x → 3/π²`. -/
theorem tendsto_muMinus_sum_div :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, muMinus n) / x) atTop
      (𝓝 mertensA) :=
  WienerIkehara.tendsto_sum_div (f := muMinus) (C := 1) (A := mertensA)
    (G := mertensGminus) sum_range_muMinus_le continuousOn_mertensGminus
    eqOn_mertensGminus (fun n => muMinus_nonneg n)

/-- **Mertens:** `M(N)/N → 0`, by subtracting the two Wiener–Ikehara
conclusions (the residues `3/π²` cancel). -/
theorem tendsto_mertensReal_div_atTop :
    Tendsto (fun N : ℕ => mertensReal N / (N : ℝ)) atTop (𝓝 0) := by
  have hplus := tendsto_muPlus_sum_div.comp tendsto_natCast_atTop_atTop
  have hminus := tendsto_muMinus_sum_div.comp tendsto_natCast_atTop_atTop
  have hsub := hplus.sub hminus
  have hev : (fun N : ℕ => mertensReal N / (N : ℝ)) =ᶠ[atTop]
      (fun N : ℕ => (∑ n ∈ Finset.Icc 0 ⌊(N : ℝ)⌋₊, muPlus n) / (N : ℝ) -
        (∑ n ∈ Finset.Icc 0 ⌊(N : ℝ)⌋₊, muMinus n) / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Nat.floor_natCast]
    have hsum0 : ∀ f : ℕ → ℝ, f 0 = 0 →
        (∑ n ∈ Finset.Icc 0 N, f n) = ∑ n ∈ Finset.Icc 1 N, f n := by
      intro f hf0
      have hins : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hins, Finset.sum_insert (by simp), hf0, zero_add]
    rw [hsum0 muPlus muPlus_zero, hsum0 muMinus muMinus_zero, ← sub_div,
      ← Finset.sum_sub_distrib]
    congr 1
    rw [mertensReal]
    apply Finset.sum_congr rfl
    intro k _
    rw [muPlus_sub_muMinus]
    rfl
  have hlim := hsub.congr' hev.symm
  simpa using hlim

/-- **Mertens, ε-form:** for every `ε > 0` there is `X₀` with
`|M(x)| ≤ ε·x` for all `x ≥ X₀`. -/
theorem mertensReal_abs_le_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ X0 : ℕ, ∀ x : ℕ, x ≥ X0 → |mertensReal x| ≤ ε * (x : ℝ) := by
  obtain ⟨X0, hX0⟩ := Metric.tendsto_atTop.mp tendsto_mertensReal_div_atTop ε hε
  refine ⟨max X0 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right X0 1) hx
  have hdist := hX0 x (le_trans (le_max_left X0 1) hx)
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, Nat.abs_cast] at hdist
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
  have hlt : |mertensReal x| / (x : ℝ) < ε := hdist
  exact ((div_lt_iff₀ hxpos).mp hlt).le

/-- `∀ Q d, X₀ ≤ Q/d → ‖M_Q(d)‖ ≤ ε·(Q/d)` (real division), from the
ε-form of Mertens and `‖M_Q(d)‖ = |M(Q/d)|`. -/
theorem mertensSum_norm_le_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ X0 : ℕ, ∀ Q d : ℕ, X0 ≤ Q / d →
      ‖((mertensSum Q d : ℤ) : ℂ)‖ ≤ ε * ((Q : ℝ) / (d : ℝ)) := by
  obtain ⟨X0, hX0⟩ := mertensReal_abs_le_epsilon hε
  refine ⟨X0, fun Q d hd => ?_⟩
  rw [norm_mertensSum_eq_abs_mertensReal]
  refine (hX0 (Q / d) hd).trans ?_
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le hε.le

/-- **ε-form Type-II bound (split Mertens input):** with
`E(d) = ε·(Q/d)` on the head `Q/d ≥ X₀(ε)` and the trivial bound
`Q/d` on the tail, Phase 148's conditional assembly
(`typeII_central_bound_of_mertens_input`) gives the dyadic bound
with coefficient sum `∑_{d≤Q} φ(d)E(d)·d·(⌊2M/d⌋+1)(⌊2N/d⌋+1)`.
The merged numerical bound is `typeII_splitSum_le` below: the
`MN` coefficient improves from `Q·log Q` (trivial input) to
`ε·Q·log Q + (X₀(ε)+1)·Q` — the sharp `(MN + Q²)` form does not
follow from `M(x) = o(x)` through this assembly and is not claimed. -/
theorem typeII_central_bound_epsilon {ε : ℝ} (hε : 0 < ε) (Q M N : ℕ)
    (α β : ℕ → ℂ)
    (hScop : ∀ m ∈ Finset.Icc (M + 1) (2 * M), ∀ d ∈ Finset.Icc 1 Q,
      m.Coprime d)
    (hTcop : ∀ n ∈ Finset.Icc (N + 1) (2 * N), ∀ d ∈ Finset.Icc 1 Q,
      n.Coprime d) :
    ∃ X0 : ℕ,
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      ≤ (∑ d ∈ Finset.Icc 1 Q, ((d.totient : ℝ) *
            (if X0 ≤ Q / d then ε * ((Q : ℝ) / (d : ℝ)) else (Q : ℝ) / (d : ℝ))) *
          ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
            (((2 * N / d + 1 : ℕ)) : ℝ))) *
        ((∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2) *
          (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2)) := by
  obtain ⟨X0, hX0⟩ := mertensSum_norm_le_epsilon hε
  refine ⟨X0, typeII_central_bound_of_mertens_input (Q := Q)
    (S := Finset.Icc (M + 1) (2 * M)) (T := Finset.Icc (N + 1) (2 * N))
    (α := α) (β := β)
    (E := fun d => if X0 ≤ Q / d then ε * ((Q : ℝ) / (d : ℝ))
      else (Q : ℝ) / (d : ℝ))
    (CS := fun d => 2 * M / d + 1) (CT := fun d => 2 * N / d + 1)
    hScop hTcop ?_ (fun d _ a => card_filter_cast_Icc_le M d a)
    (fun d _ a => card_filter_cast_Icc_le N d a)⟩
  intro d _
  by_cases hd : X0 ≤ Q / d
  · rw [ite_eq_left hd]
    exact hX0 Q d hd
  · rw [ite_eq_right hd]
    exact norm_mertensSum_le Q d

theorem cast_div_le_succ_div {Q d : ℕ} (hd : 0 < d) :
    (Q : ℝ) / (d : ℝ) ≤ ((Q / d : ℕ) : ℝ) + 1 := by
  have hlt : Q < (Q / d + 1) * d := by
    have h1 : Q % d < d := Nat.mod_lt Q hd
    have h2 : Q % d + d * (Q / d) = Q := Nat.mod_add_div Q d
    nlinarith [h1, h2]
  have hltR : (Q : ℝ) < (((Q / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
    exact_mod_cast hlt
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdpos]
  exact hltR.le

theorem sum_Icc_one_cast_id (Q : ℕ) :
    (∑ d ∈ Finset.Icc 1 Q, (d : ℝ)) = (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
  have hrange : Finset.range (Q + 1) = Finset.Icc 0 Q := by
    ext x
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  have hins : Finset.Icc 0 Q = insert 0 (Finset.Icc 1 Q) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have h1 : (∑ d ∈ Finset.range (Q + 1), (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 Q, (d : ℝ) := by
    rw [hrange, hins, Finset.sum_insert (by simp)]
    simp
  rw [← h1, ← Nat.cast_sum]
  have hg := Finset.sum_range_id_mul_two (Q + 1)
  have hgR : ((∑ i ∈ Finset.range (Q + 1), i : ℕ) : ℝ) * 2 =
      ((Q : ℝ) + 1) * (Q : ℝ) := by
    have hcast : (((∑ i ∈ Finset.range (Q + 1), i) * 2 : ℕ) : ℝ) =
        (((Q + 1) * (Q + 1 - 1) : ℕ) : ℝ) := by exact_mod_cast hg
    push_cast at hcast
    simpa using hcast
  linear_combination hgR / 2

/-- **Split-sum estimate:** the coefficient sum in
`typeII_central_bound_epsilon` is at most
`ε·Q·(4MN·H_Q + 2Q(M+N) + Q(Q+1)/2) + Q·(4MN·(X₀+1) + 2Q(M+N) + Q(Q+1)/2)`
where `H_Q = ∑_{d≤Q} 1/d`: on the head `Q/d ≥ X₀` the Mertens
`ε`-bound is used, on the tail the trivial bound together with
`Q/d ≤ X₀ + 1`. -/
theorem typeII_splitSum_le {ε : ℝ} (hε : 0 < ε) {Q M N X0 : ℕ} :
    (∑ d ∈ Finset.Icc 1 Q, ((d.totient : ℝ) *
        (if X0 ≤ Q / d then ε * ((Q : ℝ) / (d : ℝ)) else (Q : ℝ) / (d : ℝ))) *
      ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
        (((2 * N / d + 1 : ℕ)) : ℝ)))
    ≤ ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) *
          (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) +
        2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) + (Q : ℝ) * ((Q : ℝ) + 1) / 2) +
      (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1) +
        2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) + (Q : ℝ) * ((Q : ℝ) + 1) / 2) := by
  -- Pointwise bound on each summand.
  have hterm : ∀ d ∈ Finset.Icc 1 Q,
      ((d.totient : ℝ) *
          (if X0 ≤ Q / d then ε * ((Q : ℝ) / (d : ℝ)) else (Q : ℝ) / (d : ℝ))) *
        ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
          (((2 * N / d + 1 : ℕ)) : ℝ))
      ≤ (if X0 ≤ Q / d then ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) +
            2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ))
          else 4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1) +
            (Q : ℝ) * (2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ))) := by
    intro d hd
    obtain ⟨hd1, -⟩ := Finset.mem_Icc.mp hd
    have hdpos : 0 < d := hd1
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have hCSle : (((2 * M / d + 1 : ℕ)) : ℝ) ≤ 2 * (M : ℝ) / (d : ℝ) + 1 := by
      have h : ((2 * M / d : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) / (d : ℝ) :=
        Nat.cast_div_le
      push_cast at h ⊢
      linarith [h]
    have hCTle : (((2 * N / d + 1 : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / (d : ℝ) + 1 := by
      have h : ((2 * N / d : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) / (d : ℝ) :=
        Nat.cast_div_le
      push_cast at h ⊢
      linarith [h]
    have hfactor : (d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
          (((2 * N / d + 1 : ℕ)) : ℝ) ≤
        4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ) := by
      have hstep : (d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
            (((2 * N / d + 1 : ℕ)) : ℝ) ≤
          (d : ℝ) * (2 * (M : ℝ) / (d : ℝ) + 1) * (2 * (N : ℝ) / (d : ℝ) + 1) := by
        apply mul_le_mul _ hCTle (by positivity)
          (mul_nonneg (by positivity) (by positivity))
        exact mul_le_mul_of_nonneg_left hCSle (by positivity)
      refine hstep.trans_eq ?_
      field_simp
      ring
    have hφ : (d.totient : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.totient_le d
    by_cases hhead : X0 ≤ Q / d
    · rw [ite_eq_left hhead, ite_eq_left hhead]
      have hEnn : (0 : ℝ) ≤ ε * ((Q : ℝ) / (d : ℝ)) := by positivity
      have hgen : ((d.totient : ℝ) * (ε * ((Q : ℝ) / (d : ℝ)))) *
            ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
              (((2 * N / d + 1 : ℕ)) : ℝ))
          ≤ ((d : ℝ) * (ε * ((Q : ℝ) / (d : ℝ)))) *
            (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) + 2 * (N : ℝ) +
              (d : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hφ hEnn) hfactor
          (by positivity)
          (mul_nonneg (by positivity) hEnn)
      refine hgen.trans_eq ?_
      field_simp
    · rw [ite_eq_right hhead, ite_eq_right hhead]
      have hEnn : (0 : ℝ) ≤ (Q : ℝ) / (d : ℝ) := by positivity
      have hgen : ((d.totient : ℝ) * ((Q : ℝ) / (d : ℝ))) *
            ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
              (((2 * N / d + 1 : ℕ)) : ℝ))
          ≤ ((d : ℝ) * ((Q : ℝ) / (d : ℝ))) *
            (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) + 2 * (N : ℝ) +
              (d : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hφ hEnn) hfactor
          (by positivity)
          (mul_nonneg (by positivity) hEnn)
      refine hgen.trans ?_
      have hQd : (Q : ℝ) / (d : ℝ) ≤ (X0 : ℝ) + 1 := by
        refine (cast_div_le_succ_div hdpos).trans ?_
        have hlt : Q / d ≤ X0 := by omega
        have hcast : ((Q / d : ℕ) : ℝ) ≤ (X0 : ℝ) := by exact_mod_cast hlt
        linarith
      have hMNnn : (0 : ℝ) ≤ 4 * (M : ℝ) * (N : ℝ) := by positivity
      have heq : ((d : ℝ) * ((Q : ℝ) / (d : ℝ))) *
            (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) + 2 * (N : ℝ) +
              (d : ℝ)) =
          4 * (M : ℝ) * (N : ℝ) * ((Q : ℝ) / (d : ℝ)) +
            (Q : ℝ) * (2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ)) := by
        field_simp
        ring
      rw [heq]
      apply add_le_add _ le_rfl
      exact mul_le_mul_of_nonneg_left hQd hMNnn
  have hconst : (∑ _d ∈ Finset.Icc 1 Q, (2 * (M : ℝ) + 2 * (N : ℝ))) =
      (2 * (M : ℝ) + 2 * (N : ℝ)) * (Q : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  -- The full arithmetic sum `∑ (4MN/d + 2M + 2N + d)`.
  have hsumid : (∑ d ∈ Finset.Icc 1 Q,
        (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ))) =
      4 * (M : ℝ) * (N : ℝ) * (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) +
        (2 * (M : ℝ) + 2 * (N : ℝ)) * (Q : ℝ) + (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
    have hMNeq : (∑ d ∈ Finset.Icc 1 Q, 4 * (M : ℝ) * (N : ℝ) / (d : ℝ)) =
        4 * (M : ℝ) * (N : ℝ) * (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [mul_one_div]
    have h1 : ∀ d ∈ Finset.Icc 1 Q,
        (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ)) =
          4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + (2 * (M : ℝ) + 2 * (N : ℝ)) + (d : ℝ) :=
      fun d _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hMNeq, hconst, sum_Icc_one_cast_id]
  have hnonneg : ∀ d ∈ Finset.Icc 1 Q,
      (0 : ℝ) ≤ 4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) + 2 * (N : ℝ) +
        (d : ℝ) := by
    intro d _
    positivity
  -- Split the sum into head and tail.
  calc (∑ d ∈ Finset.Icc 1 Q, ((d.totient : ℝ) *
          (if X0 ≤ Q / d then ε * ((Q : ℝ) / (d : ℝ)) else (Q : ℝ) / (d : ℝ))) *
        ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
          (((2 * N / d + 1 : ℕ)) : ℝ)))
      ≤ ∑ d ∈ Finset.Icc 1 Q,
          (if X0 ≤ Q / d then ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) +
              2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ))
            else 4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1) +
              (Q : ℝ) * (2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (∑ d ∈ (Finset.Icc 1 Q).filter (fun d => X0 ≤ Q / d),
          ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) +
            2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ))) +
        (∑ e ∈ (Finset.Icc 1 Q).filter (fun e => ¬ X0 ≤ Q / e),
          (4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1) +
            (Q : ℝ) * (2 * (M : ℝ) + 2 * (N : ℝ) + (e : ℝ)))) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Q)
          (fun d => X0 ≤ Q / d)
          (fun d => if X0 ≤ Q / d then
            ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) +
              2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ))
            else 4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1) +
              (Q : ℝ) * (2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ)))]
        congr 1
        · apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mem_filter] at hd
          rw [ite_eq_left hd.2]
        · apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mem_filter] at hd
          rw [ite_eq_right hd.2]
    _ ≤ ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) *
            (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) +
          2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) + (Q : ℝ) * ((Q : ℝ) + 1) / 2) +
        (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1) +
          2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) + (Q : ℝ) * ((Q : ℝ) + 1) / 2) := by
        apply add_le_add
        · calc (∑ d ∈ (Finset.Icc 1 Q).filter (fun d => X0 ≤ Q / d),
                ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) +
                  2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ)))
            ≤ ∑ d ∈ Finset.Icc 1 Q,
                ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) +
                  2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun d hd _ => by
                  exact mul_nonneg (by positivity) (hnonneg d hd))
          _ = ε * (Q : ℝ) * (∑ d ∈ Finset.Icc 1 Q,
                (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) +
                  2 * (N : ℝ) + (d : ℝ))) := by
              rw [Finset.mul_sum]
          _ = ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) *
                (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) +
              2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) + (Q : ℝ) * ((Q : ℝ) + 1) / 2) := by
              rw [hsumid]
              ring
        · have htail_le :
              (∑ e ∈ (Finset.Icc 1 Q).filter (fun e => ¬ X0 ≤ Q / e),
                  (4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1) +
                    (Q : ℝ) * (2 * (M : ℝ) + 2 * (N : ℝ) + (e : ℝ))))
              ≤ (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1)) +
                ∑ d ∈ Finset.Icc 1 Q,
                  (Q : ℝ) * (2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ)) := by
            rw [Finset.sum_add_distrib]
            apply add_le_add
            · rw [Finset.sum_const, nsmul_eq_mul]
              have hcardle : (((Finset.Icc 1 Q).filter
                  (fun d => ¬ X0 ≤ Q / d)).card : ℝ) ≤ (Q : ℝ) := by
                have h1 := Finset.card_filter_le (Finset.Icc 1 Q)
                  (fun d => ¬ X0 ≤ Q / d)
                have h2 : (Finset.Icc 1 Q).card = Q := by
                  rw [Nat.card_Icc]; simp
                rw [h2] at h1
                exact_mod_cast h1
              exact mul_le_mul_of_nonneg_right hcardle (by positivity)
            · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun d _ _ => by positivity)
          refine htail_le.trans_eq ?_
          have hsum2 : (∑ d ∈ Finset.Icc 1 Q,
                (2 * (M : ℝ) + 2 * (N : ℝ) + (d : ℝ))) =
              (2 * (M : ℝ) + 2 * (N : ℝ)) * (Q : ℝ) +
                (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
            rw [Finset.sum_add_distrib, hconst, sum_Icc_one_cast_id]
          rw [← Finset.mul_sum, hsum2]
          ring

/-- **Merged ε-form dyadic Type-II bound:** combining
`typeII_central_bound_epsilon` with `typeII_splitSum_le`. -/
theorem typeII_central_bound_epsilon_merged {ε : ℝ} (hε : 0 < ε) (Q M N : ℕ)
    (α β : ℕ → ℂ)
    (hScop : ∀ m ∈ Finset.Icc (M + 1) (2 * M), ∀ d ∈ Finset.Icc 1 Q,
      m.Coprime d)
    (hTcop : ∀ n ∈ Finset.Icc (N + 1) (2 * N), ∀ d ∈ Finset.Icc 1 Q,
      n.Coprime d) :
    ∃ X0 : ℕ,
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      ≤ (ε * (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) *
              (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) +
            2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) + (Q : ℝ) * ((Q : ℝ) + 1) / 2) +
          (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) * ((X0 : ℝ) + 1) +
            2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) +
            (Q : ℝ) * ((Q : ℝ) + 1) / 2)) *
        ((∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2) *
          (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2)) := by
  obtain ⟨X0, hbound⟩ := typeII_central_bound_epsilon hε Q M N α β hScop hTcop
  refine ⟨X0, hbound.trans ?_⟩
  apply mul_le_mul_of_nonneg_right (typeII_splitSum_le hε (X0 := X0))
  exact mul_nonneg (Finset.sum_nonneg fun m _ => by positivity)
    (Finset.sum_nonneg fun n _ => by positivity)

end ProofGen.Erdos479
