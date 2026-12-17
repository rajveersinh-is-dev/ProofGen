module

public import ProofGen.Erdos479.Phase131Parseval

/-!
# Erdős Problem 479: Phase 131b — Large-sieve bound (primitive characters, weaker form)

**Deviation from the sharp target (read first).** The sharp large-sieve
inequality
`∑_{q≤Q} ∑^*_{χ mod q} |∑_{n≤N} a_n χ(n)|² ≤ C (N + Q²) ∑ |a_n|²`
with an *absolute* constant `C` is **not** proved here. What is proved
is the weaker, fully unconditional variant obtained by bounding each
modulus separately with the Phase 131a fixed-modulus Parseval identity
(`sum_primitive_norm_sq_le_parseval`) and summing over `q ≤ Q`:

`∑_{q≤Q} ∑^*_{χ mod q} |∑_{n≤N} a_n χ(n)|²
    ≤ (Q·N + Q²) · ∑_{n≤N} |a_n|²
    ≤ Q · (N + Q²) · ∑_{n≤N} |a_n|².`

The loss (a factor `Q` in front of `N`, i.e. `QN` instead of `N`) occurs
exactly at the per-modulus step: for a fixed modulus the Parseval class
bound costs `φ(q)·(N/q + 1) ≤ N + q`, and summing `N + q` over the `Q`
moduli gives `QN + Q²`. Recovering the sharp `N + Q²` needs
cross-modulus cancellation (Möbius/Farey spacing), which this file does
not attempt. The constant in the second form is the explicit `C = Q`
(not absolute); in the first form there is no extra constant at all
(`C = 1` in front of `QN + Q²`).

Proof ingredients, all from Phase 131a / Mathlib:

- `sum_primitive_norm_sq_le_parseval`: the primitive sub-sum at modulus
  `q` is at most the full Parseval class sum.
- Finite Cauchy–Schwarz (`norm_sum_sq_le_card_mul_sum_norm_sq`,
  Phase 26, re-exported via Phase 131a) bounds each congruence-class
  norm squared by the class cardinality times the sum of `|a n|²`
  over the class.
- A class `n ∈ [1, N]`, `(n : ZMod q) = r`, has at most `N / q + 1`
  elements (injection `n ↦ n / q` into `Icc 0 (N / q)`, injective on a
  fibre by `Nat.div_add_mod`).
- `φ(q) · (N / q + 1) ≤ q · (N / q + 1) ≤ N + q` in `ℕ`.
- The fibres over `r : ZMod q` partition `[1, N]`
  (`Finset.sum_fiberwise`), so the unit-class `|a|²`-sums add up to at
  most `∑_{n≤N} |a n|²`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Cardinality of one residue fibre in `[1, N]` modulo `q`:
at most `N / q + 1`. The map `n ↦ n / q` is injective on the fibre
(two elements of the fibre with equal quotients have equal
remainders, hence are equal by `Nat.div_add_mod`) and lands in
`Finset.Icc 0 (N / q)`. -/
theorem card_filter_natCast_le {q N : ℕ} (r : ZMod q) :
    ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = r)).card ≤ N / q + 1 := by
  have hle : ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = r)).card
      ≤ (Finset.Icc 0 (N / q)).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n / q)
    · intro n hn
      rw [Finset.mem_coe] at hn ⊢
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      exact ⟨Nat.zero_le _, Nat.div_le_div_right hn.1.2⟩
    · intro n hn m hm hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hn hm
      have hmodeq : n ≡ m [MOD q] :=
        (ZMod.natCast_eq_natCast_iff n m q).mp (hn.2.trans hm.2.symm)
      have hmod : n % q = m % q := hmodeq
      have hdiv' : n / q = m / q := hdiv
      calc n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
        _ = q * (m / q) + m % q := by rw [hdiv', hmod]
        _ = m := Nat.div_add_mod m q
  have hcard : (Finset.Icc 0 (N / q)).card = N / q + 1 := by
    simp [Nat.card_Icc]
  exact hle.trans hcard.le

/-- **Per-modulus primitive bound:** for `0 < q`,
`∑^*_{χ mod q} ‖∑_{n≤N} a n χ(n)‖² ≤ (N + q) · ∑_{n≤N} ‖a n‖²`,
via Phase 131a Parseval (`sum_primitive_norm_sq_le_parseval`),
Cauchy–Schwarz on each residue class, the fibre count
`card_filter_natCast_le`, and `φ(q)(N/q + 1) ≤ N + q`. -/
theorem sum_primitive_Icc_norm_sq_le {q N : ℕ} [NeZero q] (_hq : 0 < q) (a : ℕ → ℂ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2)
      ≤ ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hA : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hpart : (∑ r : ZMod q,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = r), ‖a n‖ ^ 2)
      = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_fiberwise (Finset.Icc 1 N) (fun n : ℕ => (n : ZMod q))
      (fun n : ℕ => ‖a n‖ ^ 2)
  have hclass : ∀ r : ZMod q,
      (if IsUnit r then
        ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = r), a n‖ ^ 2
      else 0)
        ≤ ((N / q + 1 : ℕ) : ℝ) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = r), ‖a n‖ ^ 2 := by
    intro r
    by_cases hr : IsUnit r
    · rw [ite_eq_left hr]
      have hfib := norm_sum_sq_le_card_mul_sum_norm_sq
        ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = r)) a
      have hcard : ((((Finset.Icc 1 N).filter
            (fun n : ℕ => (n : ZMod q) = r)).card : ℝ))
          ≤ ((N / q + 1 : ℕ) : ℝ) := by
        exact_mod_cast card_filter_natCast_le r
      have hnonneg : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).filter
          (fun n : ℕ => (n : ZMod q) = r), ‖a n‖ ^ 2 :=
        Finset.sum_nonneg fun n _ => by positivity
      exact hfib.trans (mul_le_mul_of_nonneg_right hcard hnonneg)
    · rw [ite_eq_right hr]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun n _ => by positivity)
  have hsumclass : (∑ r : ZMod q,
        if IsUnit r then
          ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = r), a n‖ ^ 2
        else 0)
      ≤ ((N / q + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    rw [← hpart, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => hclass r
  have hcoeff_nat : q.totient * (N / q + 1) ≤ N + q := by
    calc q.totient * (N / q + 1) ≤ q * (N / q + 1) := by
          exact Nat.mul_le_mul_right _ (Nat.totient_le q)
      _ = q * (N / q) + q := by ring
      _ ≤ N + q := by
          have h := Nat.mul_div_le N q
          omega
  have hcoeff : (q.totient : ℝ) * ((N / q + 1 : ℕ) : ℝ) ≤ (N : ℝ) + (q : ℝ) := by
    exact_mod_cast hcoeff_nat
  calc (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2)
      ≤ (q.totient : ℝ) * ∑ r : ZMod q,
          if IsUnit r then
            ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = r), a n‖ ^ 2
          else 0 :=
        sum_primitive_norm_sq_le_parseval (Finset.Icc 1 N) a
    _ ≤ (q.totient : ℝ) * (((N / q + 1 : ℕ) : ℝ) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsumclass (by positivity)
    _ = ((q.totient : ℝ) * ((N / q + 1 : ℕ) : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff hA

/-- **Large-sieve bound, weaker form (no extra constant):**
`∑_{q≤Q} ∑^*_{χ mod q} ‖∑_{n≤N} a n χ(n)‖² ≤ (Q·N + Q²) · ∑_{n≤N} ‖a n‖²`.
The sharp form would have `N + Q²` in place of `Q·N + Q²`; the factor
`Q` in front of `N` is the loss from summing the per-modulus bound
`N + q` over all `q ≤ Q` without cross-modulus cancellation. -/
theorem largeSieve_prim_weak (Q N : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
      else 0)
      ≤ ((Q : ℝ) * (N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hA : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hper : ∀ q ∈ Finset.Icc 1 Q,
      (∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
        else 0)
        ≤ ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    intro q hq
    have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
    rw [← Finset.sum_filter]
    exact @sum_primitive_Icc_norm_sq_le q N ⟨hqpos.ne'⟩ hqpos a
  have hsumle : (∑ q ∈ Finset.Icc 1 Q, ((N : ℝ) + (q : ℝ)))
      ≤ (Q : ℝ) * ((N : ℝ) + (Q : ℝ)) := by
    calc (∑ q ∈ Finset.Icc 1 Q, ((N : ℝ) + (q : ℝ)))
        ≤ ∑ _q ∈ Finset.Icc 1 Q, ((N : ℝ) + (Q : ℝ)) := by
          apply Finset.sum_le_sum
          intro q hq
          have hle : (q : ℝ) ≤ (Q : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp hq).2
          linarith
      _ = (Q : ℝ) * ((N : ℝ) + (Q : ℝ)) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          ring
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
        else 0)
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        Finset.sum_le_sum hper
    _ = (∑ q ∈ Finset.Icc 1 Q, ((N : ℝ) + (q : ℝ))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
        rw [Finset.sum_mul]
    _ ≤ ((Q : ℝ) * ((N : ℝ) + (Q : ℝ))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsumle hA
    _ = ((Q : ℝ) * (N : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring

/-- **Large-sieve bound in `(N + Q²)` shape, with explicit non-absolute
constant `C = Q`:** `∑_{q≤Q} ∑^*_{χ mod q} ‖∑_{n≤N} a n χ(n)‖²
≤ Q · (N + Q²) · ∑_{n≤N} ‖a n‖²`. This is weaker than the sharp
large-sieve inequality (which has an absolute constant); see
`largeSieve_prim_weak` for the cleaner `(Q·N + Q²)` form from which
this follows. -/
theorem largeSieve_prim (Q N : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
      else 0)
      ≤ (Q : ℝ) * ((N : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hA : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hfactor : (Q : ℝ) * (N : ℝ) + (Q : ℝ) ^ 2
      ≤ (Q : ℝ) * ((N : ℝ) + (Q : ℝ) ^ 2) := by
    by_cases hQ : Q = 0
    · subst hQ
      simp
    · have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ
      have hsq : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 3 := by
        calc (Q : ℝ) ^ 2 = (Q : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (Q : ℝ) ^ 2 * (Q : ℝ) :=
              mul_le_mul_of_nonneg_left hQ1 (by positivity)
          _ = (Q : ℝ) ^ 3 := by ring
      have hexp : (Q : ℝ) * ((N : ℝ) + (Q : ℝ) ^ 2)
          = (Q : ℝ) * (N : ℝ) + (Q : ℝ) ^ 3 := by ring
      rw [hexp]
      linarith
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
        else 0)
      ≤ ((Q : ℝ) * (N : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        largeSieve_prim_weak Q N a
    _ ≤ ((Q : ℝ) * ((N : ℝ) + (Q : ℝ) ^ 2)) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hfactor hA

end ProofGen.Erdos479
