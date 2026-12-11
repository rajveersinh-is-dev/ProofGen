module

public import ProofGen.Erdos479.Phase136TypeII
public import ProofGen.Erdos479.Phase131Parseval

/-!
# Erdős Problem 479: Phase 148 — Central-regime Type-II via double expansion

**Gate outcome (read first).** This file attempts the double-expansion
route to the central-regime Type-II bound
`Σ_{q≤Q} Σ^*_χ ‖Σ_{m∈S}Σ_{n∈T} α_m β_n χ(mn)‖² ≤ C·(MN + Q²)·(Σ|α|²)(Σ|β|²)`
on dyadic boxes `S = (M,2M]`, `T = (N,2N]`, improving Phase 136's
sup×sieve bound `8·M·(2N+Q²)·…`, which loses a factor `M` when
`Q² ≫ MN`. **Tier (A) (sharp `(MN+Q²)` with absolute constant) and
tier (B) (log/ε form) are NOT proved.** What is proved is tier (C):

1. `typeII_double_expansion`: the exact quadruple expansion
   `((Σ_{q≤Q}Σ^*_χ ‖Σ_{m,n} α_mβ_nχ(mn)‖² : ℝ) : ℂ)`
   `= Σ_{p,p' ∈ S×ˢT} (αβ)(p)·conj((αβ)(p'))·K_Q(p₁p₂, p'₁p'₂)`,
   where `K_Q(u,v) = Σ_{q≤Q}Σ^*_χ χ(u)conj(χ(v))` is `primKernel`.
2. `primKernelMod_eq_zero_of_not_coprime`: the per-modulus kernel
   vanishes unless both arguments are coprime to `q` (each character
   value is `0` there) — the non-coprime terms need no separate
   estimate, they are exactly `0`.
3. `primKernel_eq_mertens` (uniformly coprime case): the summed kernel
   in closed form
   `K_Q(u,v) = Σ_{d≤Q} φ(d)·[u≡v (mod d)]·M_Q(d)`,
   `M_Q(d) = Σ_{k≤Q/d} μ(k)` (`mertensSum`), by Phase 131's Möbius
   primitive orthogonality (`sum_primitive_char_mul_conj_eq`) and the
   divisor-sum swap `sum_Icc_divisors_eq_sum_Icc_div`.
4. `norm_primKernel_le` (unconditional) and
   `norm_primKernel_le_mertens` (uniformly coprime): the kernel is
   bounded by `Σ_d φ(d)·[u≡v (mod d)]·(Q/d)` resp. with `|M_Q(d)|` in
   place of `Q/d`. The loss is exactly the trivial bound
   `|M_Q(d)| ≤ Q/d` (`norm_mertensSum_le`): with it the `d`-sum costs
   a factor `≈ Q·log Q` on the `MN` term (see the merged bound
   `typeII_central_bound_of_coprime_support_merged`).
5. `congPairSum_le_of_coprime`: the congruence counting bound
   `Σ_{mn≡m'n' (mod d)} |α_mα_{m'}β_nβ_{n'}|`
   `≤ d·(⌊2M/d⌋+1)·(⌊2N/d⌋+1)·(Σ|α|²)(Σ|β|²)` for unit residue
   classes (support coprime to `d`), by Cauchy–Schwarz per product
   residue class modulo `d`.
6. Assembly (`typeII_bound_of_kernel_bound`,
   `typeII_central_bound_of_coprime_support`): for dyadic boxes whose
   support is coprime to every `d ≤ Q`, the mean square is at most
   `(Σ_{d≤Q} φ(d)·(Q/d)·d·(⌊2M/d⌋+1)(⌊2N/d⌋+1))·(Σ|α|²)(Σ|β|²)`,
   and the merged corollary replaces the arithmetic sum by
   `Q·(4MN·H_Q + 2Q(M+N) + Q(Q+1)/2)` with `H_Q = Σ_{d≤Q} 1/d`.

**Exact blocker for (A)/(B).** The saving over the trivial bound must
come from cancellation in `M_Q(d) = Σ_{k≤Q/d} μ(k)`, i.e. a
quantitative Mertens estimate `|M(x)| ≪ x^θ` (or at least an averaged
/Bombieri–Vinogradov-type mean value over `d`). Mathlib search
evidence (this phase): no summatory-Möbius lemma exists — greps for
`tendsto.*moebius`, `moebius.*IsLittleO`, `summatory` over
`Mathlib/NumberTheory` return nothing; the only Möbius bound is the
pointwise `ArithmeticFunction.abs_moebius_le_one`. Mathlib's PNT is
`Chebyshev.tendsto_psi_div_atTop` / `Chebyshev.isEquivalent_psi_id`
(`Mathlib/NumberTheory/LSeries/WeakPNT.lean`, lines 84 and 90):
`ψ(x) ~ x`, an `o(x)` statement with **no rate**, and the equivalent
`Σ_{n≤x} μ(n) = o(x)` is not formalised at all. Phase 132 recorded
the same obstruction (`Phase132SharpSieve.lean` lines 51–56). Even
`M(x) = o(x)` would only give an `ε`-form after splitting the
`d`-sum, not the absolute-constant bound (A); (A) needs a rate.
The conditional assembly `typeII_bound_of_kernel_bound` accepts any
kernel bound `G(d)` in place of `φ(d)·(Q/d)`, so a future
quantitative Mertens input plugs in at exactly one place.

**Support restriction (honest).** The counting step needs every
`m ∈ S`, `n ∈ T` coprime to each `d ≤ Q` (unit classes; for general
residues the count of pairs `(a,b)` with `ab = r` in `ZMod d` exceeds
`d`, e.g. `r = 0`). For arbitrary dyadic coefficients the
non-coprime-supported part is not treated here: the kernel bound
`norm_primKernel_le` is unconditional, but the counting bound is
proved only on coprime support. Removing this restriction needs a
separate treatment of the classes with `gcd(m,d) > 1`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Per-modulus primitive kernel
`K_q(u,v) = Σ^*_{χ mod q} χ(u)·conj(χ(v))`. -/
noncomputable def primKernelMod (q u v : ℕ) : ℂ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
    χ (u : ZMod q) * (starRingEnd ℂ) (χ (v : ZMod q))

/-- Summed primitive kernel `K_Q(u,v) = Σ_{q≤Q} K_q(u,v)`. -/
noncomputable def primKernel (Q u v : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 Q, primKernelMod q u v

/-- Summatory Möbius sum `M_Q(d) = Σ_{k≤Q/d} μ(k)` (as an integer). -/
def mertensSum (Q d : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (Q / d), ArithmeticFunction.moebius k

/-- Pair expansion of a squared norm: `‖Σᵢ cᵢzᵢ‖²` as a double sum
`ΣᵢΣⱼ cᵢ·conj(cⱼ)·(zᵢ·conj(zⱼ))` (cast to `ℂ`). -/
theorem norm_sq_sum_pair_expand {ι : Type*} (s : Finset ι) (c z : ι → ℂ) :
    ((‖∑ i ∈ s, c i * z i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s,
        c i * (starRingEnd ℂ) (c j) * (z i * (starRingEnd ℂ) (z j)) := by
  have hns : ((‖∑ i ∈ s, c i * z i‖ ^ 2 : ℝ) : ℂ) =
      (∑ i ∈ s, c i * z i) * (starRingEnd ℂ) (∑ i ∈ s, c i * z i) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hns, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  ring

/-- **Double-expansion identity:** the Phase 136 left-hand side, cast
to `ℂ`, equals the quadruple sum over pairs `p, p' ∈ S ×ˢ T` with
coefficients `(αβ)(p)·conj((αβ)(p'))` weighted by the summed kernel
`K_Q(p₁p₂, p'₁p'₂)`. Exact equality, no loss. -/
theorem typeII_double_expansion (Q : ℕ) (S T : Finset ℕ) (α β : ℕ → ℂ) :
    (((∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0 : ℝ)) : ℂ) =
      ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
        (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
          primKernel Q (p.1 * p.2) (p'.1 * p'.2) := by
  have hBilin : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      (∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)) =
        ∑ p ∈ S ×ˢ T, (α p.1 * β p.2) * χ (((p.1 * p.2 : ℕ)) : ZMod q) := by
    intro q χ
    rw [Finset.sum_product]
  have hterm : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ((‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
          (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
            (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
              (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))) := by
    intro q χ
    rw [hBilin χ]
    exact norm_sq_sum_pair_expand (S ×ˢ T)
      (fun p => α p.1 * β p.2)
      (fun p => χ (((p.1 * p.2 : ℕ)) : ZMod q))
  have hcast : (((∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0 : ℝ)) : ℂ) =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
            (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
              (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))) := by
    push_cast
    apply Finset.sum_congr rfl
    intro q _
    simp only [apply_ite, Complex.ofReal_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro χ _
    simpa only [Nat.cast_mul] using hterm q χ
  rw [hcast]
  -- Swap the four sums: Σ_q Σ_χ Σ_p Σ_p' ↦ Σ_p Σ_p' Σ_q Σ_χ.
  have hswap : (∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
            (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
              (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q)))) =
      ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T, ∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
            (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
              (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))) := by
    have step1 : ∀ q : ℕ,
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
            (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
              (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q)))) =
          ∑ p ∈ S ×ˢ T, ∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ∑ p' ∈ S ×ˢ T,
              (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
                (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                  (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))) :=
      fun q => Finset.sum_comm
    have step2 : ∀ (q : ℕ) (p : ℕ × ℕ),
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ∑ p' ∈ S ×ˢ T,
            (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
              (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q)))) =
          ∑ p' ∈ S ×ˢ T,
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
                (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                  (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))) :=
      fun q p => Finset.sum_comm
    calc (∑ q ∈ Finset.Icc 1 Q,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
              (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
                (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                  (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))))
        = ∑ q ∈ Finset.Icc 1 Q, ∑ p ∈ S ×ˢ T,
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ∑ p' ∈ S ×ˢ T,
                (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
                  (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                    (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))) := by
          apply Finset.sum_congr rfl
          intro q _
          exact step1 q
      _ = ∑ q ∈ Finset.Icc 1 Q, ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
                (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                  (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))) := by
          apply Finset.sum_congr rfl
          intro q _
          apply Finset.sum_congr rfl
          intro p _
          exact step2 q p
      _ = ∑ p ∈ S ×ˢ T, ∑ q ∈ Finset.Icc 1 Q, ∑ p' ∈ S ×ˢ T,
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
                (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                  (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))) :=
        Finset.sum_comm
      _ = ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T, ∑ q ∈ Finset.Icc 1 Q,
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
                (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
                  (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))) := by
          apply Finset.sum_congr rfl
          intro p _
          exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro p' _
  have hC : ∀ q : ℕ,
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
          (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
            (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q)))) =
        ((α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2)) *
          primKernelMod q (p.1 * p.2) (p'.1 * p'.2) := by
    intro q
    rw [primKernelMod, Finset.mul_sum]
  calc (∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
            (χ (((p.1 * p.2 : ℕ)) : ZMod q) *
              (starRingEnd ℂ) (χ (((p'.1 * p'.2 : ℕ)) : ZMod q))))
      = ∑ q ∈ Finset.Icc 1 Q,
          ((α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2)) *
            primKernelMod q (p.1 * p.2) (p'.1 * p'.2) :=
        Finset.sum_congr rfl fun q _ => hC q
    _ = ((α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2)) *
          (∑ q ∈ Finset.Icc 1 Q, primKernelMod q (p.1 * p.2) (p'.1 * p'.2)) := by
        rw [Finset.mul_sum]
    _ = (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
          primKernel Q (p.1 * p.2) (p'.1 * p'.2) := by
        rw [primKernel]

/-- **Kernel vanishing at non-coprime arguments:** if `u` or `v` is not
coprime to `q`, every term of `K_q(u,v)` is `0` (a Dirichlet character
vanishes at non-units), so `K_q(u,v) = 0`. -/
theorem primKernelMod_eq_zero_of_not_coprime {q u v : ℕ}
    (h : ¬ u.Coprime q ∨ ¬ v.Coprime q) : primKernelMod q u v = 0 := by
  rw [primKernelMod]
  apply Finset.sum_eq_zero
  intro χ _
  rcases h with hu | hv
  · have hz : χ (u : ZMod q) = 0 :=
      (MulChar.apply_eq_zero_iff).mpr
        (fun hunit => hu ((ZMod.isUnit_iff_coprime u q).mp hunit))
    rw [hz]; simp
  · have hz : χ (v : ZMod q) = 0 :=
      (MulChar.apply_eq_zero_iff).mpr
        (fun hunit => hv ((ZMod.isUnit_iff_coprime v q).mp hunit))
    rw [hz]; simp

/-- **Per-modulus Möbius formula** (Phase 131
`sum_primitive_char_mul_conj_eq`, restated for `primKernelMod`):
for `u, v` coprime to `q ≥ 1`,
`K_q(u,v) = Σ_{d|q} μ(q/d)·φ(d)·[u≡v (mod d)]`. -/
theorem primKernelMod_eq_moebius {q u v : ℕ} (hq : 0 < q)
    (hu : u.Coprime q) (hv : v.Coprime q) :
    primKernelMod q u v =
      ∑ d ∈ q.divisors,
        ((ArithmeticFunction.moebius (q / d) : ℂ) * (d.totient : ℂ)) *
          (if u ≡ v [MOD d] then (1 : ℂ) else 0) :=
  sum_primitive_char_mul_conj_eq hq hu hv

/-- **Divisor-sum swap:** for any `F` (in any `AddCommMonoid`),
`Σ_{q≤Q} Σ_{d|q} F(d, q/d) = Σ_{d≤Q} Σ_{k≤Q/d} F(d, k)`
(bijection `(q,d) ↦ (d, q/d)` on sigma finsets). -/
theorem sum_Icc_divisors_eq_sum_Icc_div {β : Type*} [AddCommMonoid β]
    (F : ℕ → ℕ → β) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, F d (q / d)) =
      ∑ d ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (Q / d), F d k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => (⟨x.2, x.1 / x.2⟩ : Sigma (fun _ : ℕ => ℕ))) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨q, d⟩ := x
    have hq1 : q ∈ Finset.Icc 1 Q := (Finset.mem_sigma.mp hx).1
    have hq2 : d ∈ q.divisors := (Finset.mem_sigma.mp hx).2
    obtain ⟨hqlo, hqhi⟩ := Finset.mem_Icc.mp hq1
    obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hq2
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hq2
    have hdle : d ≤ q := Nat.le_of_dvd (by omega) hdvd
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_Icc.mpr ⟨hdpos, le_trans hdle hqhi⟩, ?_⟩
    rw [Finset.mem_Icc]
    exact ⟨Nat.div_pos hdle hdpos, Nat.div_le_div_right hqhi⟩
  · intro x hx y hy hxy
    obtain ⟨q, d⟩ := x
    obtain ⟨q', d'⟩ := y
    have hx2 : d ∈ q.divisors := (Finset.mem_sigma.mp hx).2
    have hy2 : d' ∈ q'.divisors := (Finset.mem_sigma.mp hy).2
    obtain ⟨hxdvd, -⟩ := Nat.mem_divisors.mp hx2
    obtain ⟨hydvd, -⟩ := Nat.mem_divisors.mp hy2
    obtain ⟨hd, hdiv0⟩ := Sigma.mk.inj_iff.mp hxy
    subst hd
    have hdiv : q / d = q' / d := eq_of_heq hdiv0
    have hqeq : q = q' := by
      calc q = d * (q / d) := (Nat.mul_div_cancel' hxdvd).symm
        _ = d * (q' / d) := by rw [hdiv]
        _ = q' := Nat.mul_div_cancel' hydvd
    subst hqeq
    rfl
  · intro y hy
    obtain ⟨d, k⟩ := y
    have hy1 : d ∈ Finset.Icc 1 Q := (Finset.mem_sigma.mp hy).1
    have hy2 : k ∈ Finset.Icc 1 (Q / d) := (Finset.mem_sigma.mp hy).2
    obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hy1
    obtain ⟨hklo, hkhi⟩ := Finset.mem_Icc.mp hy2
    have hdpos : 0 < d := hdlo
    refine ⟨⟨d * k, d⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      have hkle : k * d ≤ Q := (Nat.le_div_iff_mul_le hdpos).mp hkhi
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdpos hklo, by
        rw [mul_comm]; exact hkle⟩, ?_⟩
      rw [Nat.mem_divisors]
      exact ⟨dvd_mul_right d k, Nat.mul_ne_zero (by omega) (by omega)⟩
    · show (⟨d, (d * k) / d⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨d, k⟩
      rw [Nat.mul_div_cancel_left k hdpos]
  · intro x _
    obtain ⟨q, d⟩ := x
    rfl

/-- **Summed kernel in closed form (uniformly coprime case):** if `u, v`
are coprime to every `q ≤ Q`, then
`K_Q(u,v) = Σ_{d≤Q} M_Q(d)·φ(d)·[u≡v (mod d)]`
with `M_Q(d) = Σ_{k≤Q/d} μ(k)` (`mertensSum`). -/
theorem primKernel_eq_mertens {Q u v : ℕ}
    (hcop : ∀ q ∈ Finset.Icc 1 Q, u.Coprime q ∧ v.Coprime q) :
    primKernel Q u v =
      ∑ d ∈ Finset.Icc 1 Q,
        ((mertensSum Q d : ℤ) : ℂ) * ((d.totient : ℂ) *
          (if u ≡ v [MOD d] then (1 : ℂ) else 0)) := by
  have hper : ∀ q ∈ Finset.Icc 1 Q,
      primKernelMod q u v =
        ∑ d ∈ q.divisors,
          ((ArithmeticFunction.moebius (q / d) : ℂ) * (d.totient : ℂ)) *
            (if u ≡ v [MOD d] then (1 : ℂ) else 0) := by
    intro q hq
    obtain ⟨hqlo, -⟩ := Finset.mem_Icc.mp hq
    exact primKernelMod_eq_moebius hqlo (hcop q hq).1 (hcop q hq).2
  calc primKernel Q u v
      = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors,
          ((ArithmeticFunction.moebius (q / d) : ℂ) * (d.totient : ℂ)) *
            (if u ≡ v [MOD d] then (1 : ℂ) else 0) := by
        rw [primKernel]
        exact Finset.sum_congr rfl hper
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors,
          (fun d k => ((ArithmeticFunction.moebius k : ℂ) * (d.totient : ℂ)) *
            (if u ≡ v [MOD d] then (1 : ℂ) else 0)) d (q / d) := rfl
    _ = ∑ d ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (Q / d),
          ((ArithmeticFunction.moebius k : ℂ) * (d.totient : ℂ)) *
            (if u ≡ v [MOD d] then (1 : ℂ) else 0) :=
        sum_Icc_divisors_eq_sum_Icc_div
          (fun d k => ((ArithmeticFunction.moebius k : ℂ) * (d.totient : ℂ)) *
            (if u ≡ v [MOD d] then (1 : ℂ) else 0)) Q
    _ = ∑ d ∈ Finset.Icc 1 Q,
          ((mertensSum Q d : ℤ) : ℂ) * ((d.totient : ℂ) *
            (if u ≡ v [MOD d] then (1 : ℂ) else 0)) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [mertensSum]
        push_cast
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring

/-- **Trivial Mertens bound:** `|M_Q(d)| ≤ Q/d` (real), by the triangle
inequality and `|μ| ≤ 1`. This is the exact loss in
`norm_primKernel_le`. -/
theorem norm_mertensSum_le (Q d : ℕ) :
    ‖((mertensSum Q d : ℤ) : ℂ)‖ ≤ (Q : ℝ) / (d : ℝ) := by
  have hcast : ((mertensSum Q d : ℤ) : ℂ) =
      ∑ k ∈ Finset.Icc 1 (Q / d), ((ArithmeticFunction.moebius k : ℤ) : ℂ) := by
    rw [mertensSum]
    push_cast
    rfl
  rw [hcast]
  calc ‖∑ k ∈ Finset.Icc 1 (Q / d), ((ArithmeticFunction.moebius k : ℤ) : ℂ)‖
      ≤ ∑ k ∈ Finset.Icc 1 (Q / d), ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 (Q / d), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        rw [Complex.norm_intCast]
        have h : |ArithmeticFunction.moebius k| ≤ 1 :=
          ArithmeticFunction.abs_moebius_le_one
        exact_mod_cast h
    _ = ((Q / d : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp
    _ ≤ (Q : ℝ) / (d : ℝ) := Nat.cast_div_le

/-- **Unconditional kernel norm bound (trivial Mertens):** for all
`u, v`, `‖K_Q(u,v)‖ ≤ Σ_{d≤Q} φ(d)·(Q/d)·[u≡v (mod d)]`. Proof: per
modulus, the kernel is `0` unless `u, v` are coprime to `q`, in which
case Phase 131's Möbius formula applies; then `|μ| ≤ 1`, the
divisor-sum swap, and counting multiples of `d` up to `Q`. -/
theorem norm_primKernel_le (Q u v : ℕ) :
    ‖primKernel Q u v‖ ≤
      ∑ d ∈ Finset.Icc 1 Q, (d.totient : ℝ) * ((Q : ℝ) / (d : ℝ)) *
        (if u ≡ v [MOD d] then (1 : ℝ) else 0) := by
  have htermnn : ∀ d : ℕ, 0 ≤ (d.totient : ℝ) *
      (if u ≡ v [MOD d] then (1 : ℝ) else 0) := by
    intro d
    split_ifs <;> positivity
  have hper : ∀ q ∈ Finset.Icc 1 Q,
      ‖primKernelMod q u v‖ ≤
        ∑ d ∈ q.divisors, (d.totient : ℝ) *
          (if u ≡ v [MOD d] then (1 : ℝ) else 0) := by
    intro q hq
    obtain ⟨hqlo, -⟩ := Finset.mem_Icc.mp hq
    by_cases hcop : u.Coprime q ∧ v.Coprime q
    · rw [primKernelMod_eq_moebius hqlo hcop.1 hcop.2]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro d _
      have hμ : ‖((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        have h : |ArithmeticFunction.moebius (q / d)| ≤ 1 :=
          ArithmeticFunction.abs_moebius_le_one
        exact_mod_cast h
      have hnorm : ‖((ArithmeticFunction.moebius (q / d) : ℂ) * (d.totient : ℂ)) *
            (if u ≡ v [MOD d] then (1 : ℂ) else 0)‖ =
          ‖((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)‖ *
            ((d.totient : ℝ) * (if u ≡ v [MOD d] then (1 : ℝ) else 0)) := by
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        split_ifs with hd
        · simp
        · simp
      rw [hnorm]
      calc ‖((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)‖ *
              ((d.totient : ℝ) * (if u ≡ v [MOD d] then (1 : ℝ) else 0))
          ≤ 1 * ((d.totient : ℝ) * (if u ≡ v [MOD d] then (1 : ℝ) else 0)) :=
            mul_le_mul_of_nonneg_right hμ (htermnn d)
        _ = (d.totient : ℝ) * (if u ≡ v [MOD d] then (1 : ℝ) else 0) := one_mul _
    · have hz : primKernelMod q u v = 0 := by
        apply primKernelMod_eq_zero_of_not_coprime
        by_contra hcon
        push Not at hcon
        exact hcop ⟨hcon.1, hcon.2⟩
      rw [hz, norm_zero]
      exact Finset.sum_nonneg fun d _ => htermnn d
  calc ‖primKernel Q u v‖
      = ‖∑ q ∈ Finset.Icc 1 Q, primKernelMod q u v‖ := rfl
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ‖primKernelMod q u v‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, (d.totient : ℝ) *
          (if u ≡ v [MOD d] then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hper
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors,
          (fun d _k => (d.totient : ℝ) *
            (if u ≡ v [MOD d] then (1 : ℝ) else 0)) d (q / d) := rfl
    _ = ∑ d ∈ Finset.Icc 1 Q, ∑ _k ∈ Finset.Icc 1 (Q / d), (d.totient : ℝ) *
          (if u ≡ v [MOD d] then (1 : ℝ) else 0) :=
        sum_Icc_divisors_eq_sum_Icc_div
          (fun d _k => (d.totient : ℝ) *
            (if u ≡ v [MOD d] then (1 : ℝ) else 0)) Q
    _ = ∑ d ∈ Finset.Icc 1 Q, ((d.totient : ℝ) *
          (if u ≡ v [MOD d] then (1 : ℝ) else 0)) * ((Q / d : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_const, Nat.card_Icc]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul]
        split_ifs with hd
        · ring
        · ring
    _ ≤ ∑ d ∈ Finset.Icc 1 Q, (d.totient : ℝ) * ((Q : ℝ) / (d : ℝ)) *
          (if u ≡ v [MOD d] then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro d _
        have hle : ((d.totient : ℝ) * (if u ≡ v [MOD d] then (1 : ℝ) else 0)) *
            ((Q / d : ℕ) : ℝ) ≤ ((d.totient : ℝ) *
              (if u ≡ v [MOD d] then (1 : ℝ) else 0)) * ((Q : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le (htermnn d)
        refine hle.trans_eq ?_
        ring

/-- **Kernel norm bound with the Mertens sum kept (uniformly coprime
case):** `‖K_Q(u,v)‖ ≤ Σ_{d≤Q} φ(d)·|M_Q(d)|·[u≡v (mod d)]`. This is
the form in which a quantitative Mertens input would improve
`norm_primKernel_le`. -/
theorem norm_primKernel_le_mertens {Q u v : ℕ}
    (hcop : ∀ q ∈ Finset.Icc 1 Q, u.Coprime q ∧ v.Coprime q) :
    ‖primKernel Q u v‖ ≤
      ∑ d ∈ Finset.Icc 1 Q, (d.totient : ℝ) * ‖((mertensSum Q d : ℤ) : ℂ)‖ *
        (if u ≡ v [MOD d] then (1 : ℝ) else 0) := by
  rw [primKernel_eq_mertens hcop]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  split_ifs with hd
  · simp [mul_comm]
  · simp

/-- Absolute congruence pair sum at modulus `d`:
`Σ_{p,p' ∈ S×ˢT} [p₁p₂ ≡ p'₁p'₂ (mod d)]·|α_{p₁}β_{p₂}α_{p'₁}β_{p'₂}|`. -/
noncomputable def congPairSum (d : ℕ) (S T : Finset ℕ) (α β : ℕ → ℂ) : ℝ :=
  ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
    if (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d] then
      ‖α p.1‖ * ‖β p.2‖ * ‖α p'.1‖ * ‖β p'.2‖
    else 0

/-- **Fibre form of the congruence pair sum:** grouping pairs by their
product residue in `ZMod d`,
`congPairSum = Σ_r (Σ_{p : p₁p₂ ≡ r} |α_{p₁}β_{p₂}|)²`. -/
theorem congPairSum_eq_sum_sq_fibre {d : ℕ} [NeZero d] (S T : Finset ℕ)
    (α β : ℕ → ℂ) :
    congPairSum d S T α β =
      ∑ r : ZMod d,
        (∑ p ∈ (S ×ˢ T).filter
          (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r),
          ‖α p.1‖ * ‖β p.2‖) ^ 2 := by
  have hiff : ∀ p p' : ℕ × ℕ,
      ((p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d]) ↔
        (((p.1 : ZMod d) * (p.2 : ZMod d)) =
          ((p'.1 : ZMod d) * (p'.2 : ZMod d))) := by
    intro p p'
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul]
  have hR : ∀ r : ZMod d,
      (∑ p ∈ (S ×ˢ T).filter
          (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r),
          ‖α p.1‖ * ‖β p.2‖) ^ 2 =
        ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
          if (((p.1 : ZMod d) * (p.2 : ZMod d)) = r) ∧
              (((p'.1 : ZMod d) * (p'.2 : ZMod d)) = r)
            then (‖α p.1‖ * ‖β p.2‖) * (‖α p'.1‖ * ‖β p'.2‖) else 0 := by
    intro r
    rw [pow_two, Finset.sum_mul_sum]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : ((p.1 : ZMod d) * (p.2 : ZMod d)) = r
    · rw [ite_eq_left hp]
      apply Finset.sum_congr rfl
      intro p' _
      by_cases hp' : ((p'.1 : ZMod d) * (p'.2 : ZMod d)) = r
      · rw [ite_eq_left hp', ite_eq_left ⟨hp, hp'⟩]
      · rw [ite_eq_right hp', ite_eq_right (fun h => hp' h.2)]
    · rw [ite_eq_right hp]
      symm
      apply Finset.sum_eq_zero
      intro p' _
      exact ite_eq_right (fun h => hp h.1)
  calc congPairSum d S T α β
      = ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
          if ((p.1 : ZMod d) * (p.2 : ZMod d)) =
              ((p'.1 : ZMod d) * (p'.2 : ZMod d))
            then (‖α p.1‖ * ‖β p.2‖) * (‖α p'.1‖ * ‖β p'.2‖) else 0 := by
        unfold congPairSum
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro p' _
        by_cases hc : (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d]
        · rw [ite_eq_left hc, ite_eq_left ((hiff p p').mp hc)]
          ring
        · rw [ite_eq_right hc,
            ite_eq_right (fun h => hc ((hiff p p').mpr h))]
    _ = ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T, ∑ r : ZMod d,
          if (((p.1 : ZMod d) * (p.2 : ZMod d)) = r) ∧
              (((p'.1 : ZMod d) * (p'.2 : ZMod d)) = r)
            then (‖α p.1‖ * ‖β p.2‖) * (‖α p'.1‖ * ‖β p'.2‖) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro p' _
        by_cases hfp : ((p.1 : ZMod d) * (p.2 : ZMod d)) =
            ((p'.1 : ZMod d) * (p'.2 : ZMod d))
        · rw [ite_eq_left hfp]
          have hsingle : (∑ r : ZMod d,
              if (((p.1 : ZMod d) * (p.2 : ZMod d)) = r) ∧
                  (((p'.1 : ZMod d) * (p'.2 : ZMod d)) = r)
                then (‖α p.1‖ * ‖β p.2‖) * (‖α p'.1‖ * ‖β p'.2‖) else 0) =
              (if (((p.1 : ZMod d) * (p.2 : ZMod d)) =
                    ((p.1 : ZMod d) * (p.2 : ZMod d))) ∧
                  (((p'.1 : ZMod d) * (p'.2 : ZMod d)) =
                    ((p.1 : ZMod d) * (p.2 : ZMod d)))
                then (‖α p.1‖ * ‖β p.2‖) * (‖α p'.1‖ * ‖β p'.2‖) else 0) :=
            Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
              (fun b _ hb => ite_eq_right (fun h => hb h.1.symm))
          rw [hsingle, ← hfp]
          simp
        · rw [ite_eq_right hfp]
          symm
          apply Finset.sum_eq_zero
          intro r _
          exact ite_eq_right (fun h => hfp (h.1.trans h.2.symm))
    _ = ∑ p ∈ S ×ˢ T, ∑ r : ZMod d, ∑ p' ∈ S ×ˢ T,
          if (((p.1 : ZMod d) * (p.2 : ZMod d)) = r) ∧
              (((p'.1 : ZMod d) * (p'.2 : ZMod d)) = r)
            then (‖α p.1‖ * ‖β p.2‖) * (‖α p'.1‖ * ‖β p'.2‖) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_comm
    _ = ∑ r : ZMod d, ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
          if (((p.1 : ZMod d) * (p.2 : ZMod d)) = r) ∧
              (((p'.1 : ZMod d) * (p'.2 : ZMod d)) = r)
            then (‖α p.1‖ * ‖β p.2‖) * (‖α p'.1‖ * ‖β p'.2‖) else 0 :=
        Finset.sum_comm
    _ = ∑ r : ZMod d,
          (∑ p ∈ (S ×ˢ T).filter
            (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r),
            ‖α p.1‖ * ‖β p.2‖) ^ 2 := by
        apply Finset.sum_congr rfl
        intro r _
        exact (hR r).symm

/-- **Fibre cardinality bound (unit classes):** if every `m ∈ S` is
coprime to `d`, each residue class of `S` has at most `CS` elements
and each of `T` at most `CT`, then the number of pairs `p ∈ S×ˢT` with
`p₁p₂ ≡ r (mod d)` is at most `d·CS·CT` (partition by the unit class
of `p₁`; the second component is then forced into one class). -/
theorem card_filter_mul_cast_le {d : ℕ} [NeZero d] {S T : Finset ℕ} {CS CT : ℕ}
    (hScop : ∀ m ∈ S, m.Coprime d)
    (hCS : ∀ a : ZMod d, (S.filter (fun m : ℕ => (m : ZMod d) = a)).card ≤ CS)
    (hCT : ∀ a : ZMod d, (T.filter (fun m : ℕ => (m : ZMod d) = a)).card ≤ CT)
    (r : ZMod d) :
    ((S ×ˢ T).filter (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r)).card
      ≤ d * CS * CT := by
  have hbound : ∀ a : ZMod d,
      (((S ×ˢ T).filter (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r)).filter
        (fun p => (p.1 : ZMod d) = a)).card ≤ CS * CT := by
    intro a
    by_cases ha : IsUnit a
    · calc (((S ×ˢ T).filter (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r)).filter
            (fun p => (p.1 : ZMod d) = a)).card
          ≤ ((S.filter (fun m : ℕ => (m : ZMod d) = a)) ×ˢ
              (T.filter (fun m : ℕ => (m : ZMod d) = a⁻¹ * r))).card := by
            apply Finset.card_le_card
            intro p hp
            obtain ⟨hpF, hpa⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpP, hpr⟩ := Finset.mem_filter.mp hpF
            obtain ⟨hpS, hpT⟩ := Finset.mem_product.mp hpP
            have hcast : (p.2 : ZMod d) = a⁻¹ * r := by
              have hr : a * (p.2 : ZMod d) = r := by
                rw [← hpa]; exact hpr
              calc (p.2 : ZMod d) = a⁻¹ * (a * (p.2 : ZMod d)) := by
                    rw [← mul_assoc, ZMod.inv_mul_of_unit a ha, one_mul]
                _ = a⁻¹ * r := by rw [hr]
            rw [Finset.mem_product]
            exact ⟨Finset.mem_filter.mpr ⟨hpS, hpa⟩,
              Finset.mem_filter.mpr ⟨hpT, hcast⟩⟩
        _ = (S.filter (fun m : ℕ => (m : ZMod d) = a)).card *
              (T.filter (fun m : ℕ => (m : ZMod d) = a⁻¹ * r)).card :=
            Finset.card_product _ _
        _ ≤ CS * CT := Nat.mul_le_mul (hCS a) (hCT _)
    · have hempty : ((S ×ˢ T).filter
            (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r)).filter
            (fun p => (p.1 : ZMod d) = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hp1
        obtain ⟨hpP, -⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpS, -⟩ := Finset.mem_product.mp hpP
        have hunit : IsUnit (p.1 : ZMod d) :=
          (ZMod.isUnit_iff_coprime _ _).mpr (hScop p.1 hpS)
        exact ha (hp1 ▸ hunit)
      rw [hempty]
      simp
  calc ((S ×ˢ T).filter (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r)).card
      = ∑ a ∈ (((S ×ˢ T).filter
            (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r))).image
          (fun p => (p.1 : ZMod d)),
          (((S ×ˢ T).filter
            (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r)).filter
            (fun p => (p.1 : ZMod d) = a)).card :=
        Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ a : ZMod d, CS * CT :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun a _ _ => Nat.zero_le _)).trans
          (Finset.sum_le_sum fun a _ => hbound a)
    _ = d * CS * CT := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card d, smul_eq_mul,
          mul_assoc]

/-- **Congruence counting bound:** under the hypotheses of
`card_filter_mul_cast_le`,
`congPairSum d S T α β ≤ d·CS·CT·(Σ_{m∈S}|α_m|²)(Σ_{n∈T}|β_n|²)`,
by Cauchy–Schwarz inside each product-residue fibre. -/
theorem congPairSum_le_of_coprime {d : ℕ} [NeZero d] {S T : Finset ℕ}
    {α β : ℕ → ℂ} {CS CT : ℕ}
    (hScop : ∀ m ∈ S, m.Coprime d)
    (hCS : ∀ a : ZMod d, (S.filter (fun m : ℕ => (m : ZMod d) = a)).card ≤ CS)
    (hCT : ∀ a : ZMod d, (T.filter (fun m : ℕ => (m : ZMod d) = a)).card ≤ CT) :
    congPairSum d S T α β ≤ (d : ℝ) * (CS : ℝ) * (CT : ℝ) *
      (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
  rw [congPairSum_eq_sum_sq_fibre]
  have hcs : ∀ r : ZMod d,
      (∑ p ∈ (S ×ˢ T).filter (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r),
          ‖α p.1‖ * ‖β p.2‖) ^ 2 ≤
        ((d * CS * CT : ℕ) : ℝ) *
          ∑ p ∈ (S ×ˢ T).filter (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r),
            (‖α p.1‖ * ‖β p.2‖) ^ 2 := by
    intro r
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_filter_mul_cast_le hScop hCS hCT r)
      (Finset.sum_nonneg fun p _ => by positivity)
  calc (∑ r : ZMod d,
        (∑ p ∈ (S ×ˢ T).filter (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r),
          ‖α p.1‖ * ‖β p.2‖) ^ 2)
      ≤ ∑ r : ZMod d, ((d * CS * CT : ℕ) : ℝ) *
          ∑ p ∈ (S ×ˢ T).filter (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r),
            (‖α p.1‖ * ‖β p.2‖) ^ 2 :=
        Finset.sum_le_sum fun r _ => hcs r
    _ = ((d * CS * CT : ℕ) : ℝ) *
          (∑ p ∈ S ×ˢ T, (‖α p.1‖ * ‖β p.2‖) ^ 2) := by
        have hfiber : (∑ r : ZMod d,
            ∑ p ∈ (S ×ˢ T).filter
              (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)) = r),
              (‖α p.1‖ * ‖β p.2‖) ^ 2) =
            ∑ p ∈ S ×ˢ T, (‖α p.1‖ * ‖β p.2‖) ^ 2 :=
          Finset.sum_fiberwise (S ×ˢ T)
            (fun p => ((p.1 : ZMod d) * (p.2 : ZMod d)))
            (fun p => (‖α p.1‖ * ‖β p.2‖) ^ 2)
        rw [← hfiber, Finset.mul_sum]
    _ = (d : ℝ) * (CS : ℝ) * (CT : ℝ) *
          (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
        rw [Finset.sum_product]
        have hprod : (∑ m ∈ S, ∑ n ∈ T, (‖α m‖ * ‖β n‖) ^ 2) =
            (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro n _
          rw [mul_pow]
        rw [hprod]
        push_cast
        ring

/-- **Residue-class count in a dyadic interval:** each class modulo
`d` meets `(M, 2M]` in at most `⌊2M/d⌋ + 1` points (injection
`m ↦ m / d`, injective on a congruence class). -/
theorem card_filter_cast_Icc_le (M d : ℕ) (a : ZMod d) :
    ((Finset.Icc (M + 1) (2 * M)).filter (fun m : ℕ => (m : ZMod d) = a)).card
      ≤ 2 * M / d + 1 := by
  have hcard : (Finset.range (2 * M / d + 1)).card = 2 * M / d + 1 :=
    Finset.card_range _
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun m => m / d) ?_ ?_
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter] at hm
    obtain ⟨-, hm2⟩ := Finset.mem_Icc.mp hm.1
    rw [Finset.mem_coe, Finset.mem_range]
    exact lt_of_le_of_lt (Nat.div_le_div_right hm2) (Nat.lt_succ_self _)
  · intro m hm n hn hmn
    rw [Finset.mem_coe, Finset.mem_filter] at hm hn
    have hmod : m % d = n % d :=
      (ZMod.natCast_eq_natCast_iff m n d).mp (hm.2.trans hn.2.symm)
    have h1 : d * (m / d) + m % d = m := Nat.div_add_mod m d
    have h2 : d * (n / d) + n % d = n := Nat.div_add_mod n d
    have hmn' : m / d = n / d := hmn
    calc m = d * (m / d) + m % d := h1.symm
      _ = d * (n / d) + n % d := by rw [hmn', hmod]
      _ = n := h2

/-- **Assembly (kernel-bound form):** given any bound
`‖K_Q(u,v)‖ ≤ Σ_{d≤Q} G(d)·[u≡v (mod d)]` on the occurring pairs and
the counting inputs, the Type-II mean square is at most
`(Σ_{d≤Q} G(d)·d·CS(d)·CT(d))·(Σ|α|²)(Σ|β|²)`. This is the single
point where a quantitative Mertens input `G(d) = φ(d)·|M_Q(d)|` would
enter. -/
theorem typeII_bound_of_kernel_bound {Q : ℕ} {S T : Finset ℕ} {α β : ℕ → ℂ}
    {G : ℕ → ℝ} {CS CT : ℕ → ℕ}
    (hGnn : ∀ d ∈ Finset.Icc 1 Q, 0 ≤ G d)
    (hK : ∀ p ∈ S ×ˢ T, ∀ p' ∈ S ×ˢ T,
      ‖primKernel Q (p.1 * p.2) (p'.1 * p'.2)‖ ≤
        ∑ d ∈ Finset.Icc 1 Q, G d *
          (if (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d] then (1 : ℝ) else 0))
    (hScop : ∀ d ∈ Finset.Icc 1 Q, ∀ m ∈ S, m.Coprime d)
    (hCS : ∀ d ∈ Finset.Icc 1 Q, ∀ a : ZMod d,
      (S.filter (fun m : ℕ => (m : ZMod d) = a)).card ≤ CS d)
    (hCT : ∀ d ∈ Finset.Icc 1 Q, ∀ a : ZMod d,
      (T.filter (fun m : ℕ => (m : ZMod d) = a)).card ≤ CT d) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ (∑ d ∈ Finset.Icc 1 Q, G d * ((d : ℝ) * (CS d : ℝ) * (CT d : ℝ))) *
        ((∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) := by
  have hnn0 : 0 ≤ (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0) := by
    apply Finset.sum_nonneg
    intro q _
    apply Finset.sum_nonneg
    intro χ _
    split_ifs
    · positivity
    · exact le_refl 0
  have hexp := typeII_double_expansion Q S T α β
  have hnorm : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0) =
      ‖∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
        (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
          primKernel Q (p.1 * p.2) (p'.1 * p'.2)‖ := by
    rw [← hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn0]
  have hcoeff : ∀ p p' : ℕ × ℕ,
      ‖(α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2)‖ =
        ‖α p.1‖ * ‖β p.2‖ * ‖α p'.1‖ * ‖β p'.2‖ := by
    intro p p'
    simp only [norm_mul, starRingEnd_apply, norm_star]
    ring
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      = ‖∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
          (α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
            primKernel Q (p.1 * p.2) (p'.1 * p'.2)‖ := hnorm
    _ ≤ ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
          ‖(α p.1 * β p.2) * (starRingEnd ℂ) (α p'.1 * β p'.2) *
            primKernel Q (p.1 * p.2) (p'.1 * p'.2)‖ :=
        (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
    _ ≤ ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
          (‖α p.1‖ * ‖β p.2‖ * ‖α p'.1‖ * ‖β p'.2‖) *
            (∑ d ∈ Finset.Icc 1 Q, G d *
              (if (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d] then (1 : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro p' hp'
        rw [norm_mul, hcoeff p p']
        exact mul_le_mul_of_nonneg_left (hK p hp p' hp') (by positivity)
    _ = ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T, ∑ d ∈ Finset.Icc 1 Q,
          G d * (if (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d] then
            ‖α p.1‖ * ‖β p.2‖ * ‖α p'.1‖ * ‖β p'.2‖ else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro p' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        split_ifs with hd
        · ring
        · simp
    _ = ∑ d ∈ Finset.Icc 1 Q, G d * congPairSum d S T α β := by
        have hswap1 : (∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T, ∑ d ∈ Finset.Icc 1 Q,
            G d * (if (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d] then
              ‖α p.1‖ * ‖β p.2‖ * ‖α p'.1‖ * ‖β p'.2‖ else 0)) =
            ∑ d ∈ Finset.Icc 1 Q, ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
              G d * (if (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d] then
                ‖α p.1‖ * ‖β p.2‖ * ‖α p'.1‖ * ‖β p'.2‖ else 0) := by
          calc (∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T, ∑ d ∈ Finset.Icc 1 Q,
                G d * (if (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d] then
                  ‖α p.1‖ * ‖β p.2‖ * ‖α p'.1‖ * ‖β p'.2‖ else 0))
              = ∑ p ∈ S ×ˢ T, ∑ d ∈ Finset.Icc 1 Q, ∑ p' ∈ S ×ˢ T,
                  G d * (if (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d] then
                    ‖α p.1‖ * ‖β p.2‖ * ‖α p'.1‖ * ‖β p'.2‖ else 0) := by
                apply Finset.sum_congr rfl
                intro p _
                exact Finset.sum_comm
            _ = ∑ d ∈ Finset.Icc 1 Q, ∑ p ∈ S ×ˢ T, ∑ p' ∈ S ×ˢ T,
                  G d * (if (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d] then
                    ‖α p.1‖ * ‖β p.2‖ * ‖α p'.1‖ * ‖β p'.2‖ else 0) :=
                Finset.sum_comm
        rw [hswap1]
        apply Finset.sum_congr rfl
        intro d _
        rw [congPairSum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
    _ ≤ ∑ d ∈ Finset.Icc 1 Q,
          (G d * ((d : ℝ) * (CS d : ℝ) * (CT d : ℝ))) *
            ((∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
        have hdI : NeZero d := ⟨hdpos.ne'⟩
        have hle : G d * congPairSum d S T α β ≤
            G d * ((d : ℝ) * (CS d : ℝ) * (CT d : ℝ) *
              (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (@congPairSum_le_of_coprime d hdI S T α β (CS d) (CT d)
              (hScop d hd) (hCS d hd) (hCT d hd))
            (hGnn d hd)
        calc G d * congPairSum d S T α β
            ≤ G d * ((d : ℝ) * (CS d : ℝ) * (CT d : ℝ) *
                (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) := hle
          _ = (G d * ((d : ℝ) * (CS d : ℝ) * (CT d : ℝ))) *
                ((∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) := by ring
    _ = (∑ d ∈ Finset.Icc 1 Q, G d * ((d : ℝ) * (CS d : ℝ) * (CT d : ℝ))) *
          ((∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) := by
        rw [← Finset.sum_mul]

/-- **Conditional central bound (Mertens input made explicit):** if
`E` bounds the summatory Möbius sums (`|M_Q(d)| ≤ E d` for `d ≤ Q`)
and the dyadic support is coprime to every `d ≤ Q`, then the mean
square is at most
`(Σ_{d≤Q} φ(d)·E(d)·d·CS(d)·CT(d))·(Σ|α|²)(Σ|β|²)`. With the trivial
input `E(d) = Q/d` this is `typeII_central_bound_of_coprime_support`;
a quantitative Mertens rate (absent from Mathlib, see header) would
improve it at exactly this point. -/
theorem typeII_central_bound_of_mertens_input {Q : ℕ} {S T : Finset ℕ}
    {α β : ℕ → ℂ} {E : ℕ → ℝ} {CS CT : ℕ → ℕ}
    (hScop : ∀ m ∈ S, ∀ d ∈ Finset.Icc 1 Q, m.Coprime d)
    (hTcop : ∀ n ∈ T, ∀ d ∈ Finset.Icc 1 Q, n.Coprime d)
    (hE : ∀ d ∈ Finset.Icc 1 Q, ‖((mertensSum Q d : ℤ) : ℂ)‖ ≤ E d)
    (hCS : ∀ d ∈ Finset.Icc 1 Q, ∀ a : ZMod d,
      (S.filter (fun m : ℕ => (m : ZMod d) = a)).card ≤ CS d)
    (hCT : ∀ d ∈ Finset.Icc 1 Q, ∀ a : ZMod d,
      (T.filter (fun m : ℕ => (m : ZMod d) = a)).card ≤ CT d) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ (∑ d ∈ Finset.Icc 1 Q, ((d.totient : ℝ) * E d) *
        ((d : ℝ) * (CS d : ℝ) * (CT d : ℝ))) *
        ((∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) := by
  refine typeII_bound_of_kernel_bound
    (G := fun d => (d.totient : ℝ) * E d) ?_ ?_
    (fun d hd m hm => hScop m hm d hd) hCS hCT
  · intro d hd
    exact mul_nonneg (Nat.cast_nonneg _)
      ((norm_nonneg _).trans (hE d hd))
  · intro p hp p' hp'
    obtain ⟨hpS, hpT⟩ := Finset.mem_product.mp hp
    obtain ⟨hpS', hpT'⟩ := Finset.mem_product.mp hp'
    have hcoppair : ∀ q ∈ Finset.Icc 1 Q,
        (p.1 * p.2).Coprime q ∧ (p'.1 * p'.2).Coprime q := by
      intro q hq
      exact ⟨(Nat.coprime_mul_iff_left).mpr
          ⟨hScop p.1 hpS q hq, hTcop p.2 hpT q hq⟩,
        (Nat.coprime_mul_iff_left).mpr
          ⟨hScop p'.1 hpS' q hq, hTcop p'.2 hpT' q hq⟩⟩
    refine (norm_primKernel_le_mertens hcoppair).trans
      (Finset.sum_le_sum fun d hd => ?_)
    have hifnn : (0 : ℝ) ≤
        (if (p.1 * p.2) ≡ (p'.1 * p'.2) [MOD d] then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hE d hd) (Nat.cast_nonneg _)) hifnn

/-- **Dyadic central bound on coprime support (trivial Mertens):**
for dyadic boxes `(M,2M]`, `(N,2N]` with support coprime to every
`d ≤ Q`,
`Σ_{q≤Q}Σ^*_χ ‖Σ_{m,n} α_mβ_nχ(mn)‖²`
`≤ (Σ_{d≤Q} φ(d)(Q/d)·d·(⌊2M/d⌋+1)(⌊2N/d⌋+1))·(Σ|α|²)(Σ|β|²)`.
The loss against the target `(MN+Q²)` is exactly the trivial
Mertens bound `|M_Q(d)| ≤ Q/d` (see `norm_mertensSum_le`) composed
with `φ(d) ≤ d`; quantified in closed form by
`typeII_central_bound_of_coprime_support_merged`. -/
theorem typeII_central_bound_of_coprime_support (Q M N : ℕ) (α β : ℕ → ℂ)
    (hScop : ∀ m ∈ Finset.Icc (M + 1) (2 * M), ∀ d ∈ Finset.Icc 1 Q,
      m.Coprime d)
    (_hTcop : ∀ n ∈ Finset.Icc (N + 1) (2 * N), ∀ d ∈ Finset.Icc 1 Q,
      n.Coprime d) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ (∑ d ∈ Finset.Icc 1 Q, ((d.totient : ℝ) * ((Q : ℝ) / (d : ℝ))) *
        ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
          (((2 * N / d + 1 : ℕ)) : ℝ))) *
        ((∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2) *
          (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2)) :=
  typeII_bound_of_kernel_bound
    (G := fun d => (d.totient : ℝ) * ((Q : ℝ) / (d : ℝ)))
    (CS := fun d => 2 * M / d + 1) (CT := fun d => 2 * N / d + 1)
    (fun d _ => by positivity)
    (fun p _ p' _ => norm_primKernel_le Q _ _)
    (fun d hd m hm => hScop m hm d hd)
    (fun d _ a => card_filter_cast_Icc_le M d a)
    (fun d _ a => card_filter_cast_Icc_le N d a)

/-- **Merged dyadic bound with explicit loss:** on coprime support,
`Σ_{q≤Q}Σ^*_χ ‖Σ_{m,n} α_mβ_nχ(mn)‖²`
`≤ Q·(4MN·H_Q + 2Q(M+N) + Q(Q+1)/2)·(Σ|α|²)(Σ|β|²)`,
`H_Q = Σ_{d≤Q} 1/d`. Against the target `(MN+Q²)`: the `MN` term
carries a loss factor `≈ Q·log Q`, the `Q²` term a loss `≈ Q` —
exactly the trivial-Mertens loss, localised. -/
theorem typeII_central_bound_of_coprime_support_merged (Q M N : ℕ)
    (α β : ℕ → ℂ)
    (hScop : ∀ m ∈ Finset.Icc (M + 1) (2 * M), ∀ d ∈ Finset.Icc 1 Q,
      m.Coprime d)
    (hTcop : ∀ n ∈ Finset.Icc (N + 1) (2 * N), ∀ d ∈ Finset.Icc 1 Q,
      n.Coprime d) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) *
          (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) +
        2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) + (Q : ℝ) * ((Q : ℝ) + 1) / 2) *
        ((∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2) *
          (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2)) := by
  have hsumid : ∀ Q : ℕ, (∑ d ∈ Finset.Icc 1 Q, (d : ℝ)) =
      (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
    intro Q
    induction Q with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ n + 1), ih]
      push_cast
      ring
  have hfactor : ∀ d ∈ Finset.Icc 1 Q,
      ((d.totient : ℝ) * ((Q : ℝ) / (d : ℝ))) *
          ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
            (((2 * N / d + 1 : ℕ)) : ℝ)) ≤
        (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) +
          2 * (N : ℝ) + (d : ℝ)) := by
    intro d hd
    obtain ⟨hd1, -⟩ := Finset.mem_Icc.mp hd
    have hdposℕ : 0 < d := hd1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposℕ
    have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hdpos
    have hφ : (d.totient : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.totient_le d
    have hCSr : (((2 * M / d + 1 : ℕ)) : ℝ) ≤ 2 * (M : ℝ) / (d : ℝ) + 1 := by
      have h := Nat.cast_div_le (α := ℝ) (m := 2 * M) (n := d)
      push_cast
      push_cast at h
      linarith [h]
    have hCTr : (((2 * N / d + 1 : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / (d : ℝ) + 1 := by
      have h := Nat.cast_div_le (α := ℝ) (m := 2 * N) (n := d)
      push_cast
      push_cast at h
      linarith [h]
    have hQdnn : (0 : ℝ) ≤ (Q : ℝ) / (d : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hEnn : (0 : ℝ) ≤ 2 * (M : ℝ) / (d : ℝ) + 1 := by positivity
    have hFnn : (0 : ℝ) ≤ 2 * (N : ℝ) / (d : ℝ) + 1 := by positivity
    calc ((d.totient : ℝ) * ((Q : ℝ) / (d : ℝ))) *
            ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
              (((2 * N / d + 1 : ℕ)) : ℝ))
        = (((d.totient : ℝ) * ((Q : ℝ) / (d : ℝ))) * (d : ℝ)) *
            (((2 * M / d + 1 : ℕ)) : ℝ) * (((2 * N / d + 1 : ℕ)) : ℝ) := by
          ring
      _ ≤ (((d : ℝ) * ((Q : ℝ) / (d : ℝ))) * (d : ℝ)) *
            (2 * (M : ℝ) / (d : ℝ) + 1) * (2 * (N : ℝ) / (d : ℝ) + 1) := by
          apply mul_le_mul _ hCTr (Nat.cast_nonneg _) (by positivity)
          apply mul_le_mul _ hCSr (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hQdnn)
              (Nat.cast_nonneg _))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hφ hQdnn) (Nat.cast_nonneg _)
      _ = (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) +
            2 * (N : ℝ) + (d : ℝ)) := by
          field_simp
          ring
  have hsumle : (∑ d ∈ Finset.Icc 1 Q,
        ((d.totient : ℝ) * ((Q : ℝ) / (d : ℝ))) *
          ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
            (((2 * N / d + 1 : ℕ)) : ℝ)))
      ≤ (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) *
          (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) +
        2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) + (Q : ℝ) * ((Q : ℝ) + 1) / 2) := by
    calc (∑ d ∈ Finset.Icc 1 Q,
          ((d.totient : ℝ) * ((Q : ℝ) / (d : ℝ))) *
            ((d : ℝ) * (((2 * M / d + 1 : ℕ)) : ℝ) *
              (((2 * N / d + 1 : ℕ)) : ℝ)))
        ≤ ∑ d ∈ Finset.Icc 1 Q, (Q : ℝ) *
            (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) + 2 * (N : ℝ) +
              (d : ℝ)) :=
          Finset.sum_le_sum hfactor
      _ = (Q : ℝ) * (∑ d ∈ Finset.Icc 1 Q,
            (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) + 2 * (N : ℝ) +
              (d : ℝ))) := by
          rw [Finset.mul_sum]
      _ = (Q : ℝ) * (4 * (M : ℝ) * (N : ℝ) *
            (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) +
          2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) +
            (Q : ℝ) * ((Q : ℝ) + 1) / 2) := by
          have hsplit : (∑ d ∈ Finset.Icc 1 Q,
                (4 * (M : ℝ) * (N : ℝ) / (d : ℝ) + 2 * (M : ℝ) +
                  2 * (N : ℝ) + (d : ℝ))) =
              (∑ d ∈ Finset.Icc 1 Q, 4 * (M : ℝ) * (N : ℝ) / (d : ℝ)) +
                (∑ d ∈ Finset.Icc 1 Q, (2 * (M : ℝ) + 2 * (N : ℝ))) +
                (∑ d ∈ Finset.Icc 1 Q, (d : ℝ)) := by
            simp only [Finset.sum_add_distrib]
            ring
          have h1 : (∑ d ∈ Finset.Icc 1 Q,
                4 * (M : ℝ) * (N : ℝ) / (d : ℝ)) =
              4 * (M : ℝ) * (N : ℝ) * (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d _
            ring
          have h2 : (∑ d ∈ Finset.Icc 1 Q, (2 * (M : ℝ) + 2 * (N : ℝ))) =
              2 * (Q : ℝ) * ((M : ℝ) + (N : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc]
            simp only [Nat.add_sub_cancel, nsmul_eq_mul]
            ring
          rw [hsplit, h1, h2, hsumid Q]
  have hProdnn : (0 : ℝ) ≤ (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2) *
      (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2) :=
    mul_nonneg (Finset.sum_nonneg fun m _ => by positivity)
      (Finset.sum_nonneg fun n _ => by positivity)
  refine (typeII_central_bound_of_coprime_support Q M N α β hScop hTcop).trans ?_
  exact mul_le_mul_of_nonneg_right hsumle hProdnn

end ProofGen.Erdos479
