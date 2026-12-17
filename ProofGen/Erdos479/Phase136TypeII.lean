module

public import ProofGen.Erdos479.Phase135BrunTitchmarsh

/-!
# Erdős Problem 479: Phase 136 — Type-II bilinear mean-value estimates

**Gate outcome (read first).** This file proves a dyadic-box Type-II
mean bound by the sup-times-sieve route, in the exact form proved:

`typeII_box_mean_le` (general boxes `S`, `T ⊆ [1, N₂]`):
`∑_{q≤Q}∑^*_χ ‖∑_{m∈S}∑_{n∈T} α_m β_n χ(mn)‖²
  ≤ 8·|S|·(N₂ + Q²)·(∑_{m∈S}|α_m|²)(∑_{n∈T}|β_n|²)`,

and its dyadic specialisation `typeII_dyadic_mean_le` (`S = (M,2M]`,
`T = (N,2N]`, `|S| = M`, `N₂ = 2N`):
`≤ 8·M·(2N + Q²)·(∑|α|²)(∑|β|²)`, plus the symmetric version
(`typeII_dyadic_mean_le_symm`, `8·N·(2M + Q²)·…`), their minimum, and
the clean subrange form `24·M·N·…` when `Q² ≤ N`
(`typeII_dyadic_mean_le_of_sq_le`).

**Proof route.** Factor `χ(mn) = χ(m)χ(n)`
(`bilinCharSum_eq_mul`), so the bilinear sum is `A(χ)B(χ)`; bound
`|A(χ)|² ≤ |S|·∑|α|²` by Cauchy–Schwarz
(`norm_charSum_sq_le`, using `‖χ‖ ≤ 1`); then bound
`∑_{q≤Q}∑^*_χ |B(χ)|²` by the sharp large sieve
(`largeSieve_prim_sharp`, Phase 133, constant `8`), applied to `β`
truncated outside `T`.

**What is NOT proved (honest comparison).** The sup bound loses a
factor `M` (resp. `N` in the symmetric route) in the regime
`Q² ≫ N`: at `M = N = √X`, `Q² = X` the proved bound is of size
`X^{5/2}` for unit coefficients, worse than the trivial
`(X + Q²)·X·log X` scale. The saving over applying the sieve
directly to the convolution coefficients is a `log²` saving only in
the subrange `Q² ≲ N` (resp. `Q² ≲ M`). Closing the `Q² ≫ N` regime
needs a genuinely different input (a fourth-moment / mean-value
treatment of `A(χ)B(χ)`, not sup×sieve), and the full Vaughan
Type-II piece additionally involves the `*ζ` convolution and the
`mn ≤ X` hyperbola cut, neither of which is treated here. Hence no
Brun–Titchmarsh improvement is claimed: the assembled bound from
Phase 135 (`psiAP_le_prime`) is **not** improved by this file.
`typeII_dyadic_vaughanCore_mean_le` records the proved bound for
the `ζ`-free bilinear core `(μ − μ_{≤u}) × (Λ − Λ_{≤v})` on a dyadic
box, with the coefficient `ℓ²` norms estimated explicitly.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Dyadic-box factorisation:** for a Dirichlet character `χ`,
`∑_{m∈S}∑_{n∈T} α_m β_n χ(mn) = (∑_{m∈S} α_m χ(m))·(∑_{n∈T} β_n χ(n))`,
from `χ(mn) = χ(m)χ(n)` (`map_mul` for `MulChar`) and
`Finset.sum_mul_sum`. -/
theorem bilinCharSum_eq_mul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S T : Finset ℕ) (α β : ℕ → ℂ) :
    (∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q))
      = (∑ m ∈ S, α m * χ (m : ZMod q)) * (∑ n ∈ T, β n * χ (n : ZMod q)) := by
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  have hcast : ((m * n : ℕ) : ZMod q) = (m : ZMod q) * (n : ZMod q) :=
    Nat.cast_mul m n
  rw [hcast, map_mul]
  ring

/-- **Trivial sup bound for one character sum:** for every `χ`,
`‖∑_{m∈S} α_m χ(m)‖² ≤ |S|·∑_{m∈S}‖α_m‖²`, by Cauchy–Schwarz
(`norm_sum_sq_le_card_mul_sum_norm_sq`, Phase 26) and `‖χ(m)‖ ≤ 1`. -/
theorem norm_charSum_sq_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (α : ℕ → ℂ) :
    ‖∑ m ∈ S, α m * χ (m : ZMod q)‖ ^ 2
      ≤ (S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2 := by
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq S
    (fun m => α m * χ (m : ZMod q))
  refine hcs.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro m _
  calc ‖α m * χ (m : ZMod q)‖ ^ 2 = ‖α m‖ ^ 2 * ‖χ (m : ZMod q)‖ ^ 2 := by
        rw [norm_mul, mul_pow]
    _ ≤ ‖α m‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _)) (by positivity)
    _ = ‖α m‖ ^ 2 := mul_one _

/-- **General box Type-II mean bound (sup × sharp sieve):** for boxes
`S, T` with `T ⊆ [1, N₂]`,
`∑_{q≤Q}∑^*_χ ‖∑_{m∈S}∑_{n∈T} α_m β_n χ(mn)‖²
  ≤ 8·|S|·(N₂ + Q²)·(∑_{m∈S}‖α_m‖²)(∑_{n∈T}‖β_n‖²)`.
The `β`-sum over `T` is bounded by `largeSieve_prim_sharp` (Phase 133)
applied to `β` truncated outside `T`; the `α`-factor is pulled out
by the trivial sup bound `norm_charSum_sq_le`. -/
theorem typeII_box_mean_le {Q N₂ : ℕ} {S T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 N₂) (α β : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ 8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2)
        * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
  have hSαnn : 0 ≤ ∑ m ∈ S, ‖α m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => by positivity
  have hCαnn : 0 ≤ (S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) hSαnn
  set β' : ℕ → ℂ := fun n => if n ∈ T then β n else 0 with hβ'def
  have hB_eq : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      (∑ n ∈ Finset.Icc 1 N₂, β' n * χ (n : ZMod q))
        = ∑ n ∈ T, β n * χ (n : ZMod q) := by
    intro q χ
    calc (∑ n ∈ Finset.Icc 1 N₂, β' n * χ (n : ZMod q))
        = ∑ n ∈ T, β' n * χ (n : ZMod q) :=
          (Finset.sum_subset hT (fun n _ hnT => by simp [hβ'def, hnT])).symm
      _ = ∑ n ∈ T, β n * χ (n : ZMod q) := by
          apply Finset.sum_congr rfl
          intro n hn
          simp [hβ'def, hn]
  have hβsq_eq : (∑ n ∈ Finset.Icc 1 N₂, ‖β' n‖ ^ 2)
      = ∑ n ∈ T, ‖β n‖ ^ 2 := by
    calc (∑ n ∈ Finset.Icc 1 N₂, ‖β' n‖ ^ 2)
        = ∑ n ∈ T, ‖β' n‖ ^ 2 :=
          (Finset.sum_subset hT (fun n _ hnT => by simp [hβ'def, hnT])).symm
      _ = ∑ n ∈ T, ‖β n‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro n hn
          simp [hβ'def, hn]
  have hBmean : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 else 0)
      ≤ 8 * ((N₂ : ℝ) + (Q : ℝ) ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
    have h := largeSieve_prim_sharp Q N₂ β'
    have heq : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ n ∈ Finset.Icc 1 N₂, β' n * χ (n : ZMod q)‖ ^ 2 else 0)
        = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro χ _
      by_cases hp : χ.IsPrimitive <;> simp [hp, hB_eq χ]
    rw [heq, hβsq_eq] at h
    exact h
  have hterm : ∀ q ∈ Finset.Icc 1 Q, ∀ χ : DirichletCharacter ℂ q,
      (if χ.IsPrimitive then
        ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2 else 0)
      ≤ ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
        * (if χ.IsPrimitive then ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 else 0) := by
    intro q _ χ
    by_cases hp : χ.IsPrimitive
    · simp only [hp, ite_true]
      rw [bilinCharSum_eq_mul χ S T α β, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (norm_charSum_sq_le χ S α) (by positivity)
    · simp [hp]
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2 else 0)
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
            * (if χ.IsPrimitive then ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun χ _ => hterm q hq χ
    _ = ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
          * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
              if χ.IsPrimitive then ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 else 0) := by
        simp only [← Finset.mul_sum]
    _ ≤ ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
          * (8 * ((N₂ : ℝ) + (Q : ℝ) ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hBmean hCαnn
    _ = 8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by ring

/-- **Dyadic Type-II mean bound:** for `α` on `(M, 2M]`, `β` on
`(N, 2N]` (sums written over the boxes `Finset.Icc (M+1) (2M)` and
`Finset.Icc (N+1) (2N)`),
`∑_{q≤Q}∑^*_χ ‖∑_{m∈(M,2M]}∑_{n∈(N,2N]} α_m β_n χ(mn)‖²
  ≤ 8·M·(2N + Q²)·(∑|α|²)(∑|β|²)`.
This is `typeII_box_mean_le` with `|S| = M` and `N₂ = 2N`. -/
theorem typeII_dyadic_mean_le (Q M N : ℕ) (α β : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ 8 * (M : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2)
        * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
        * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2) := by
  have hcard : (Finset.Icc (M + 1) (2 * M)).card = M := by
    rw [Nat.card_Icc]
    omega
  have hsub : Finset.Icc (N + 1) (2 * N) ⊆ Finset.Icc 1 (2 * N) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega, hx2⟩
  have h := typeII_box_mean_le (Q := Q) (S := Finset.Icc (M + 1) (2 * M))
    (T := Finset.Icc (N + 1) (2 * N)) (N₂ := 2 * N) hsub α β
  rw [hcard] at h
  have hcast : (((2 * N : ℕ)) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  rw [hcast] at h
  exact h

/-- **Symmetric dyadic Type-II mean bound:** the same sum is also
`≤ 8·N·(2M + Q²)·(∑|α|²)(∑|β|²)`, by swapping the roles of the two
variables (sup bound on the `β`-sum, sieve on the `α`-sum). -/
theorem typeII_dyadic_mean_le_symm (Q M N : ℕ) (α β : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ 8 * (N : ℝ) * (2 * (M : ℝ) + (Q : ℝ) ^ 2)
        * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
        * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2) := by
  have h := typeII_dyadic_mean_le Q N M β α
  have heq : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ n ∈ Finset.Icc (N + 1) (2 * N), ∑ m ∈ Finset.Icc (M + 1) (2 * M),
            β n * α m * χ ((n * m : ℕ) : ZMod q)‖ ^ 2
        else 0 := by
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hp : χ.IsPrimitive
    · simp only [hp, ite_true]
      have hdouble : (∑ m ∈ Finset.Icc (M + 1) (2 * M),
            ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            α m * β n * χ ((m * n : ℕ) : ZMod q))
          = ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            ∑ m ∈ Finset.Icc (M + 1) (2 * M),
            β n * α m * χ ((n * m : ℕ) : ZMod q) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro n _
        apply Finset.sum_congr rfl
        intro m _
        have hcast : ((m * n : ℕ) : ZMod q) = ((n * m : ℕ) : ZMod q) := by
          rw [mul_comm m n]
        rw [hcast]
        ring
      rw [hdouble]
    · simp [hp]
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ n ∈ Finset.Icc (N + 1) (2 * N),
              ∑ m ∈ Finset.Icc (M + 1) (2 * M),
              β n * α m * χ ((n * m : ℕ) : ZMod q)‖ ^ 2
          else 0 := heq
    _ ≤ 8 * (N : ℝ) * (2 * (M : ℝ) + (Q : ℝ) ^ 2)
          * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2)
          * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2) := h
    _ = 8 * (N : ℝ) * (2 * (M : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
          * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2) := by ring

/-- **Dyadic Type-II bound as a minimum of the two routes:**
the mean square is at most the minimum of the `8·M·(2N + Q²)` and
`8·N·(2M + Q²)` bounds. -/
theorem typeII_dyadic_mean_le_min (Q M N : ℕ) (α β : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ min (8 * (M : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
          * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2))
        (8 * (N : ℝ) * (2 * (M : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
          * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2)) :=
  le_min (typeII_dyadic_mean_le Q M N α β)
    (typeII_dyadic_mean_le_symm Q M N α β)

/-- **Clean subrange form:** if `Q² ≤ N`, the dyadic bound improves
to `≤ 24·M·N·(∑|α|²)(∑|β|²)` (the `Q²` term is absorbed by `2N`).
This is the regime where the sup×sieve route genuinely saves a
logarithmic factor over applying the sieve directly to the
convolution coefficients; see the file header. -/
theorem typeII_dyadic_mean_le_of_sq_le {Q M N : ℕ} (α β : ℕ → ℂ)
    (hQ : (Q : ℝ) ^ 2 ≤ (N : ℝ)) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ 24 * (M : ℝ) * (N : ℝ)
        * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
        * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2) := by
  have hSαnn : 0 ≤ ∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => by positivity
  have hSβnn : 0 ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hfacnn : (0 : ℝ) ≤ 8 * (M : ℝ)
      * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
      * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2) := by
    positivity
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      ≤ 8 * (M : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
          * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2) :=
        typeII_dyadic_mean_le Q M N α β
    _ = (8 * (M : ℝ)
          * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
          * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2))
          * (2 * (N : ℝ) + (Q : ℝ) ^ 2) := by ring
    _ ≤ (8 * (M : ℝ)
          * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
          * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2))
          * (3 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hQ]) hfacnn
    _ = 24 * (M : ℝ) * (N : ℝ)
          * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
          * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2) := by ring

/-- **Support form of the dyadic bound:** if `α` vanishes outside
`(M, 2M]` and `β` vanishes outside `(N, 2N]`, the sums may be taken
over `[1, 2M]` and `[1, 2N]` with the same bound. -/
theorem typeII_dyadic_support_mean_le (Q M N : ℕ) (α β : ℕ → ℂ)
    (hα : ∀ m : ℕ, m ∉ Finset.Icc (M + 1) (2 * M) → α m = 0)
    (hβ : ∀ n : ℕ, n ∉ Finset.Icc (N + 1) (2 * N) → β n = 0) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ Finset.Icc 1 (2 * M), ∑ n ∈ Finset.Icc 1 (2 * N),
          α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ 8 * (M : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2)
        * (∑ m ∈ Finset.Icc 1 (2 * M), ‖α m‖ ^ 2)
        * (∑ n ∈ Finset.Icc 1 (2 * N), ‖β n‖ ^ 2) := by
  have hsubM : Finset.Icc (M + 1) (2 * M) ⊆ Finset.Icc 1 (2 * M) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega, hx2⟩
  have hsubN : Finset.Icc (N + 1) (2 * N) ⊆ Finset.Icc 1 (2 * N) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega, hx2⟩
  have hsumα : (∑ m ∈ Finset.Icc 1 (2 * M), ‖α m‖ ^ 2)
      = ∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2 :=
    (Finset.sum_subset hsubM (fun m _ hm => by rw [hα m hm]; simp)).symm
  have hsumβ : (∑ n ∈ Finset.Icc 1 (2 * N), ‖β n‖ ^ 2)
      = ∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2 :=
    (Finset.sum_subset hsubN (fun n _ hn => by rw [hβ n hn]; simp)).symm
  have hdouble : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      (∑ m ∈ Finset.Icc 1 (2 * M), ∑ n ∈ Finset.Icc 1 (2 * N),
        α m * β n * χ ((m * n : ℕ) : ZMod q))
      = ∑ m ∈ Finset.Icc (M + 1) (2 * M),
        ∑ n ∈ Finset.Icc (N + 1) (2 * N),
        α m * β n * χ ((m * n : ℕ) : ZMod q) := by
    intro q χ
    calc (∑ m ∈ Finset.Icc 1 (2 * M), ∑ n ∈ Finset.Icc 1 (2 * N),
          α m * β n * χ ((m * n : ℕ) : ZMod q))
        = ∑ m ∈ Finset.Icc 1 (2 * M),
          ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          α m * β n * χ ((m * n : ℕ) : ZMod q) := by
          apply Finset.sum_congr rfl
          intro m _
          exact (Finset.sum_subset hsubN
            (fun n _ hn => by rw [hβ n hn]; simp)).symm
      _ = ∑ m ∈ Finset.Icc (M + 1) (2 * M),
          ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          α m * β n * χ ((m * n : ℕ) : ZMod q) :=
          (Finset.sum_subset hsubM
            (fun m _ hm => by simp [hα m hm])).symm
  have heq : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ Finset.Icc 1 (2 * M), ∑ n ∈ Finset.Icc 1 (2 * N),
            α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ Finset.Icc (M + 1) (2 * M),
            ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0 := by
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hp : χ.IsPrimitive
    · simp only [hp, ite_true]
      rw [hdouble χ]
    · simp [hp]
  rw [heq, hsumα, hsumβ]
  exact typeII_dyadic_mean_le Q M N α β

/-- **Vaughan-core dyadic bound (the `ζ`-free bilinear core):** for
`u ≤ M`, `v ≤ N`, `1 ≤ N`, the dyadic bilinear sum with coefficients
`α_m = (μ − μ_{≤u})(m)` (so `α_m = μ(m)`, `|α_m| ≤ 1`, on the box)
and `β_n = (Λ − Λ_{≤v})(n)` (so `β_n = Λ(n) ≤ log(2N)` on the box)
satisfies
`∑_{q≤Q}∑^*_χ ‖∑_{m∈(M,2M]}∑_{n∈(N,2N]} α_m β_n χ(mn)‖²
  ≤ 8·M²·N·(2N + Q²)·(log(2N))²`.
This is the bilinear core of Phase 135's Type-II piece
`vaughanTypeII u v` **without** the final `*ζ` convolution and
without the `mn ≤ X` cut (the boxes here are independent); it is
not by itself the full Vaughan Type-II estimate. -/
theorem typeII_dyadic_vaughanCore_mean_le {Q M N u v : ℕ}
    (hu : u ≤ M) (hv : v ≤ N) (hN : 1 ≤ N) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ)
            * (((ArithmeticFunction.vonMangoldt
                - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)
            * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ 8 * (M : ℝ) ^ 2 * (N : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2)
        * (Real.log (2 * (N : ℝ))) ^ 2 := by
  have hNℝ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlognn : 0 ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_nonneg (by linarith [hNℝ])
  have hcardM : (Finset.Icc (M + 1) (2 * M)).card = M := by
    rw [Nat.card_Icc]; omega
  have hcardN : (Finset.Icc (N + 1) (2 * N)).card = N := by
    rw [Nat.card_Icc]; omega
  have hαsq : ∀ m ∈ Finset.Icc (M + 1) (2 * M),
      ‖(((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    intro m hm
    obtain ⟨hm1, -⟩ := Finset.mem_Icc.mp hm
    have hval : (moebiusR - truncAF u moebiusR) m = moebiusR m := by
      rw [sub_apply, truncAF_apply,
        ite_eq_right (by omega : ¬ m ≤ u), sub_zero]
    have hμabs : |moebiusR m| ≤ 1 := by
      have e : moebiusR m = ((ArithmeticFunction.moebius m : ℤ) : ℝ) := by
        unfold moebiusR
        rw [ArithmeticFunction.intCoe_apply]
      rw [e, ← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) hμabs
  have hαsum : (∑ m ∈ Finset.Icc (M + 1) (2 * M),
        ‖(((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ)‖ ^ 2)
      ≤ (M : ℝ) := by
    calc (∑ m ∈ Finset.Icc (M + 1) (2 * M),
          ‖(((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ)‖ ^ 2)
        ≤ ∑ _m ∈ Finset.Icc (M + 1) (2 * M), (1 : ℝ) :=
          Finset.sum_le_sum hαsq
      _ = (M : ℝ) := by
          rw [Finset.sum_const, hcardM]
          simp
  have hβsq : ∀ n ∈ Finset.Icc (N + 1) (2 * N),
      ‖(((ArithmeticFunction.vonMangoldt
          - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)‖ ^ 2
        ≤ (Real.log (2 * (N : ℝ))) ^ 2 := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hval : (ArithmeticFunction.vonMangoldt
        - truncAF v ArithmeticFunction.vonMangoldt) n
        = ArithmeticFunction.vonMangoldt n := by
      rw [sub_apply, truncAF_apply,
        ite_eq_right (by omega : ¬ n ≤ v), sub_zero]
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hnle : (n : ℝ) ≤ 2 * (N : ℝ) := by
      have hcast : (n : ℝ) ≤ (((2 * N : ℕ)) : ℝ) := by exact_mod_cast hn2
      push_cast at hcast
      exact hcast
    have hΛle : ArithmeticFunction.vonMangoldt n ≤ Real.log (2 * (N : ℝ)) :=
      (ArithmeticFunction.vonMangoldt_le_log).trans
        (Real.log_le_log hnpos hnle)
    rw [hval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hΛle 2
  have hβsum : (∑ n ∈ Finset.Icc (N + 1) (2 * N),
        ‖(((ArithmeticFunction.vonMangoldt
            - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)‖ ^ 2)
      ≤ (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by
    calc (∑ n ∈ Finset.Icc (N + 1) (2 * N),
          ‖(((ArithmeticFunction.vonMangoldt
              - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)‖ ^ 2)
        ≤ ∑ _n ∈ Finset.Icc (N + 1) (2 * N),
            (Real.log (2 * (N : ℝ))) ^ 2 :=
          Finset.sum_le_sum hβsq
      _ = (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by
          rw [Finset.sum_const, hcardN]
          simp [nsmul_eq_mul]
  have hApos : (0 : ℝ) ≤ 8 * (M : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2) := by
    positivity
  have hSβnn : 0 ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N),
      ‖(((ArithmeticFunction.vonMangoldt
          - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have h := typeII_dyadic_mean_le Q M N
    (fun m => (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ))
    (fun n => (((ArithmeticFunction.vonMangoldt
      - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ))
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ)
              * (((ArithmeticFunction.vonMangoldt
                  - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)
              * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      ≤ 8 * (M : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ Finset.Icc (M + 1) (2 * M),
              ‖(((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ)‖ ^ 2)
          * (∑ n ∈ Finset.Icc (N + 1) (2 * N),
              ‖(((ArithmeticFunction.vonMangoldt
                  - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)‖ ^ 2) :=
        h
    _ ≤ 8 * (M : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2)
          * (M : ℝ) * ((N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hαsum hApos) hβsum hSβnn
          (mul_nonneg hApos (Nat.cast_nonneg M))
    _ = 8 * (M : ℝ) ^ 2 * (N : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2)
          * (Real.log (2 * (N : ℝ))) ^ 2 := by ring

end ProofGen.Erdos479
