module

public import ProofGen.Erdos479.Phase164UniformBT

/-!
# Erdős Problem 479: Phase 165 — Single prime-modulus ψ mean values

**Gate outcome (read first).** Tier **(C)**: components proved, the
mean-value hypothesis itself is *not* discharged. Precisely:

* **Scale check (heuristic, not a disproof).** For prime `q`, Parseval
  gives `∑_{χ≠1} |ψ(X,χ)|² = φ(q)·∑_a |ψ(X;q,a) − m|²`-type variance
  (`m` the coprime mean). Random-phase heuristic:
  `E|ψ(X,χ)|² ≈ ∑_{(n,q)=1} Λ(n)² ≈ X·log X`, hence the sum over the
  `φ(q)−1` non-principal characters is typically `≈ φ(q)·X·log X`.
  Phase 164's `UniformPsiMeanHyp164 C` asks for `≤ C·X²/φ(q)`. The
  ratio typical/RHS is `≈ φ(q)²·log X/(C·X) ≤ log X / C` in the range
  `q² ≤ X`, maximal `≈ log X/C` at `q² ≈ X`. So `UniformPsiMeanHyp164`
  as stated is expected to **fail by a log factor** (a rigorous
  lower bound of BDH strength is not formalised here and is not
  claimed). The scale-consistent correction is
  `UniformPsiMeanHyp165Log` (below): `≤ C·X²·log(X+2)/φ(q)`, whose
  ratio to the typical size is `≈ φ(q)²/(C·X) ≤ 1/C` in range.
* **Tier (B)-conditional.** Under the named hypothesis
  `UniformPsiMeanHyp165Log C` (resp. its square-log weakening
  `UniformPsiMeanHyp165LogSq`), Phase 164's assembly
  (`psiAP_le_of_erase_normSq_le164`) gives the BT-shaped bound with a
  `√log` loss:
  `π(X;q,a) ≤ √X + 24X/(φ log X) + 2√C·X·√(log(X+2))/(φ log X)
   ≤ C'·X/(φ(q)·√(log X))` in the range `φ(q)·log X ≤ √X`
  (`uniformBT_prime_of_uniformPsiMeanHyp165Log165_ex`). The hypothesis
  is **not** proved here.
* **Unconditional components proved (Tier C).**
  1. Exact prime-modulus kernel for `χ≠1` (divisors of prime `q` are
     only `1,q`, so Phase 148's `primKernelMod` collapses):
     `∑_{χ≠1} χ(u)conj(χ(v)) = φ(q)−1` if `u≡v`, `−1` if coprime and
     incongruent, `0` if `q∤u` or `q∤v` fails — and
     `‖primKernelMod q u v‖ ≤ φ(q)` unconditionally.
  2. Single-modulus mean for *any* coefficient sequence (Phase 131b's
     per-modulus Parseval bound, specialised from primitive-filter to
     erase-`1` at prime `q`):
     `∑_{χ≠1} ‖∑_{n≤X} aₙχ(n)‖² ≤ (X+q)·∑|aₙ|²` — note `X+q`, not the
     averaged `X+q²`. Applied to `Λ`: `∑_{χ≠1}|ψ(X,χ)|² ≤ 24·X²·log X`
     for `q²≤X` (`sum_erase_psiChi_norm_sq_le_sq165`), and hence an
     unconditional prime-modulus `π` bound with constant `10` in place
     of Phase 164's `28` (`piAP_le_prime_sq_le165`) — still with the
     `√φ(q)` loss, **not** Brun–Titchmarsh.
  3. Type-I₁ single-modulus mean from Phase 135's pointwise bound:
     `≤ (X+q)·X·(u·log X)²`.
  4. Single-modulus bilinear (Type-II) bound by factorisation ×
     component 2, dyadic form, and the Vaughan-core specialisation
     `(μ−μ_{≤u})×(Λ−Λ_{≤v})`:
     `≤ M²·N·(2N+q)·(log 2N)²` summed over `χ≠1 mod q`
     (compare Phase 136's averaged `8M²N(2N+Q²)(log 2N)²`).
  5. Coprime-support reduction at prime `q`: in any character sum,
     terms with `q∣m` or `q∣n` vanish, so boxes may be filtered to
     `(m,q)=(n,q)=1`. This satisfies the *single-prime* kernel
     coprimality, but **not** Phase 149's averaged hypothesis
     (coprime to every `d≤Q`), which Vaughan boxes do not satisfy.
  6. Vaughan three-piece assembly inequality for the erase-sum.

**Exact remaining obstruction.** Components 2–4 lose precisely the
factor `φ(q)` against `UniformPsiMeanHyp165Log` (they bound
all-character Parseval quantities, discarding the `−1` off-diagonal
kernel cancellation): the unconditional bound is `24X²log X` versus
the target `C·X²log(X+2)/φ(q)`. Closing this needs saving-strength
Type-I₂/Type-II mean estimates (Bombieri–Vinogradov / BDH strength)
for the pieces of `psiChi_vaughan` — i.e. essentially
`UniformPsiMeanHyp165Log` itself for the pieces. No such input is in
Mathlib or Phases 131–164 (Phase 164 header, items 1–3). Erdős 479
remains open; `UniformSplitPrimeUpperHypFour`, `AbcPow10`, etc. are
not discharged here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Corrected log¹ hypothesis (Phase 165).** For prime `q`, `2≤X`,
`q²≤X`: `∑_{χ≠1} ‖psiChi X χ‖² ≤ C·X²·log(X+2)/φ(q)`. Scale-consistent
with the typical size `φ(q)·X·log X` in the range `q²≤X` (see header);
**not proved** in this phase. -/
def UniformPsiMeanHyp165Log (C : ℝ) : Prop :=
  ∀ X q : ℕ, q.Prime → 2 ≤ X → (q : ℝ) ^ 2 ≤ (X : ℝ) →
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖psiChi X χ‖ ^ 2)
      ≤ C * (X : ℝ) ^ 2 * Real.log ((X : ℝ) + 2) / (q.totient : ℝ)

/-- **Square-log weakening (Phase 165).** As
`UniformPsiMeanHyp165Log` but with `(log(X+2))²`; strictly weaker for
`X ≥ 2`, also **not proved** here. -/
def UniformPsiMeanHyp165LogSq (C : ℝ) : Prop :=
  ∀ X q : ℕ, q.Prime → 2 ≤ X → (q : ℝ) ^ 2 ≤ (X : ℝ) →
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖psiChi X χ‖ ^ 2)
      ≤ C * (X : ℝ) ^ 2 * (Real.log ((X : ℝ) + 2)) ^ 2 / (q.totient : ℝ)

/-- **Exact prime kernel, coprime case:** for prime `q` and
`u, v` coprime to `q`,
`∑_{χ≠1} χ(u)·conj(χ(v)) = φ(q)−1` if `u≡v (mod q)`, else `−1`.
From Phase 131's all-character orthogonality
(`sum_char_mul_conj_char_nat`) minus the principal term `1`. This is
Phase 148's `primKernelMod` at prime `q` (divisors `{1,q}`: the
`d=1` term `μ(q)φ(1) = −1`, the `d=q` term `φ(q)·[u≡v]`). -/
theorem sum_erase_char_mul_conj_prime165 {q : ℕ} (hq : q.Prime) {u v : ℕ}
    (hu : u.Coprime q) (hv : v.Coprime q) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      χ (u : ZMod q) * (starRingEnd ℂ) (χ (v : ZMod q))) =
      if u ≡ v [MOD q] then ((q.totient : ℂ) - 1) else -1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hunit_u : IsUnit (u : ZMod q) := (ZMod.isUnit_iff_coprime u q).mpr hu
  have hunit_v : IsUnit (v : ZMod q) := (ZMod.isUnit_iff_coprime v q).mpr hv
  have hterm1 : (1 : DirichletCharacter ℂ q) (u : ZMod q)
        * (starRingEnd ℂ) ((1 : DirichletCharacter ℂ q) (v : ZMod q)) = 1 := by
    rw [MulChar.one_apply hunit_u, MulChar.one_apply hunit_v]
    simp
  have hall := sum_char_mul_conj_char_nat (q := q) hu hv
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ q =>
      χ (u : ZMod q) * (starRingEnd ℂ) (χ (v : ZMod q)))
    (Finset.mem_univ (1 : DirichletCharacter ℂ q))
  rw [hterm1, hall] at hsplit
  by_cases hcong : u ≡ v [MOD q]
  · simp only [hcong, ite_true] at hsplit ⊢
    calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ (u : ZMod q) * (starRingEnd ℂ) (χ (v : ZMod q)))
        = (1 + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ (u : ZMod q) * (starRingEnd ℂ) (χ (v : ZMod q))) - 1 := by ring
      _ = (q.totient : ℂ) - 1 := by rw [hsplit]
  · simp only [hcong, ite_false] at hsplit ⊢
    calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ (u : ZMod q) * (starRingEnd ℂ) (χ (v : ZMod q)))
        = (1 + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ (u : ZMod q) * (starRingEnd ℂ) (χ (v : ZMod q))) - 1 := by ring
      _ = -1 := by rw [hsplit]; ring

/-- **Exact prime kernel, non-coprime case:** if `u` or `v` is not
coprime to `q`, every term vanishes (Dirichlet characters vanish at
non-units), so the erase-sum of the kernel is `0`. -/
theorem sum_erase_char_mul_conj_eq_zero165 {q : ℕ} {u v : ℕ}
    (h : ¬ u.Coprime q ∨ ¬ v.Coprime q) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      χ (u : ZMod q) * (starRingEnd ℂ) (χ (v : ZMod q))) = 0 := by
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

/-- **Prime-modulus primitive kernel in closed form:** Phase 148's
`primKernelMod q u v` at prime `q` (where primitive = non-principal,
Phase 135) is `φ(q)−1` / `−1` / `0` in the three cases above. No
Mertens sum over divisors is needed at a single prime modulus: the
divisors of `q` are only `1` and `q`. -/
theorem primKernelMod_prime165 {q : ℕ} (hq : q.Prime) (u v : ℕ) :
    primKernelMod q u v =
      if u.Coprime q ∧ v.Coprime q then
        (if u ≡ v [MOD q] then ((q.totient : ℂ) - 1) else -1)
      else 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [primKernelMod, filter_isPrimitive_prime hq]
  by_cases hc : u.Coprime q ∧ v.Coprime q
  · rw [ite_eq_left hc]
    exact sum_erase_char_mul_conj_prime165 hq hc.1 hc.2
  · rw [ite_eq_right hc]
    exact sum_erase_char_mul_conj_eq_zero165 (not_and_or.mp hc)

/-- **Prime kernel bound (unconditional):**
`‖primKernelMod q u v‖ ≤ φ(q)` for prime `q`, all `u, v`. -/
theorem norm_primKernelMod_prime_le165 {q : ℕ} (hq : q.Prime) (u v : ℕ) :
    ‖primKernelMod q u v‖ ≤ (q.totient : ℝ) := by
  have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  rw [primKernelMod_prime165 hq u v]
  split_ifs with hc hcong
  · have heq : ((q.totient : ℂ) - 1) = (((q.totient : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hφ1])]
    linarith [hφ1]
  · simp only [norm_neg, norm_one]
    exact hφ1
  · simp only [norm_zero]
    exact Nat.cast_nonneg q.totient

/-- **Single-modulus mean bound (prime modulus, erase form):** for
prime `q` and any complex coefficients `a`,
`∑_{χ≠1} ‖∑_{n≤X} aₙχ(n)‖² ≤ (X+q)·∑_{n≤X}‖aₙ‖²`. This is Phase 131b's
per-modulus Parseval bound `sum_primitive_Icc_norm_sq_le` with the
primitive filter identified with erase-`1` (Phase 135). Note the
`X+q` (single modulus) in place of the averaged large sieve's
`X+Q²`. -/
theorem sum_erase_norm_sq_le165 {q : ℕ} (hq : q.Prime) (N : ℕ) (a : ℕ → ℂ) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2)
      ≤ ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [← filter_isPrimitive_prime hq]
  exact sum_primitive_Icc_norm_sq_le hq.pos a

/-- **Single-modulus mean bound for real coefficient sequences**
(`psiChiOf` form): `∑_{χ≠1} ‖psiChiOf a X χ‖² ≤ (X+q)·∑_{n≤X}(a n)²`
for prime `q`. -/
theorem sum_erase_psiChiOf_norm_sq_le165 {q : ℕ} (hq : q.Prime) (a : ℕ → ℝ)
    (X : ℕ) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖psiChiOf a X χ‖ ^ 2)
      ≤ ((X : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 X, (a n) ^ 2 := by
  have h := sum_erase_norm_sq_le165 hq X (fun n => ((a n : ℝ) : ℂ))
  have hnorm : ∀ n : ℕ, ‖((a n : ℝ) : ℂ)‖ ^ 2 = (a n) ^ 2 := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have heq : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChiOf a X χ‖ ^ 2)
      = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖∑ n ∈ Finset.Icc 1 X, ((a n : ℝ) : ℂ) * χ (n : ZMod q)‖ ^ 2 := rfl
  rw [heq]
  refine h.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun n _ => hnorm n

/-- **Unconditional single-modulus ψ mean (prime `q`):**
`∑_{χ≠1} ‖psiChi X χ‖² ≤ (X+q)·12·X·log X` for `X ≥ 1`, from
component `sum_erase_psiChiOf_norm_sq_le165` at `a = Λ` and Phase 135's
`∑ Λ(n)² ≤ 12X·log X`. This is exactly a factor `≈φ(q)` weaker than
`UniformPsiMeanHyp165Log` (see header). -/
theorem sum_erase_psiChi_norm_sq_le165 {q : ℕ} (hq : q.Prime) (X : ℕ)
    (hX : 1 ≤ X) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖psiChi X χ‖ ^ 2)
      ≤ ((X : ℝ) + (q : ℝ)) * (12 * (X : ℝ) * Real.log (X : ℝ)) := by
  have h := sum_erase_psiChiOf_norm_sq_le165 hq
    (fun n => ArithmeticFunction.vonMangoldt n) X
  have heq : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChi X χ‖ ^ 2)
      = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2 := rfl
  rw [heq]
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left (sum_vonMangoldt_sq_Icc_le X hX) (by positivity)

/-- **Cleaned unconditional ψ mean in the range `q² ≤ X`:**
`∑_{χ≠1} ‖psiChi X χ‖² ≤ 24·X²·log X` (using `q ≤ X`). Compare
`UniformPsiMeanHyp165Log`: this lacks the `1/φ(q)` — the exact loss
pinpointed in the header. -/
theorem sum_erase_psiChi_norm_sq_le_sq165 {q X : ℕ} (hq : q.Prime)
    (hX : 2 ≤ X) (hqX : (q : ℝ) ^ 2 ≤ (X : ℝ)) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖psiChi X χ‖ ^ 2)
      ≤ 24 * (X : ℝ) ^ 2 * Real.log (X : ℝ) := by
  have h1 := sum_erase_psiChi_norm_sq_le165 hq X (by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.pos
  have hqXle : (q : ℝ) ≤ (X : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((q : ℝ) - 1) * (q : ℝ) :=
      mul_nonneg (by linarith [hq1]) (Nat.cast_nonneg q)
    nlinarith [hqX, hnn]
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChi X χ‖ ^ 2)
      ≤ ((X : ℝ) + (q : ℝ)) * (12 * (X : ℝ) * Real.log (X : ℝ)) := h1
    _ ≤ (2 * (X : ℝ)) * (12 * (X : ℝ) * Real.log (X : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [hqXle]
    _ = 24 * (X : ℝ) ^ 2 * Real.log (X : ℝ) := by ring

/-- **Type-I₁ single-modulus mean (prime `q`):**
`∑_{χ≠1} ‖psiChiOf (vaughanTypeI1 u) X χ‖² ≤ (X+q)·X·(u·log X)²` for
`X ≥ 1`, from `sum_erase_psiChiOf_norm_sq_le165` and Phase 135's
pointwise bound `vaughanTypeI1_abs_le`. Even at `u = 1` this is of
size `X²(log X)²`, a factor `≈φ(q)·log X` above the
`UniformPsiMeanHyp165Log` target — the pointwise coefficient bound
discards the cancellation in the `d`-sum (see header). -/
theorem sum_erase_vaughanTypeI1_norm_sq_le165 {q : ℕ} (hq : q.Prime) (u X : ℕ)
    (hX : 1 ≤ X) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2)
      ≤ ((X : ℝ) + (q : ℝ)) * ((X : ℝ) * ((u : ℝ) * Real.log (X : ℝ)) ^ 2) := by
  have hcoeff : ∑ n ∈ Finset.Icc 1 X, (vaughanTypeI1 u n) ^ 2
      ≤ (X : ℝ) * ((u : ℝ) * Real.log (X : ℝ)) ^ 2 := by
    calc ∑ n ∈ Finset.Icc 1 X, (vaughanTypeI1 u n) ^ 2
        ≤ ∑ _n ∈ Finset.Icc 1 X, ((u : ℝ) * Real.log (X : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          have h := vaughanTypeI1_abs_le u hn
          calc (vaughanTypeI1 u n) ^ 2 = |vaughanTypeI1 u n| ^ 2 := by
                rw [sq_abs]
            _ ≤ ((u : ℝ) * Real.log (X : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = (X : ℝ) * ((u : ℝ) * Real.log (X : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp [nsmul_eq_mul]
  have h := sum_erase_psiChiOf_norm_sq_le165 hq
    (fun n => vaughanTypeI1 u n) X
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left hcoeff (by positivity)

/-- **Single-modulus bilinear (Type-II) mean bound:** for prime `q`,
boxes `S, T` with `T ⊆ [1, N₂]`, arbitrary complex `α, β`,
`∑_{χ≠1} ‖∑_{m∈S}∑_{n∈T} αₘβₙχ(mn)‖²
  ≤ |S|·(N₂+q)·(∑_{m∈S}|αₘ|²)(∑_{n∈T}|βₙ|²)`.
Proof: factorise `χ(mn)=χ(m)χ(n)` (Phase 136 `bilinCharSum_eq_mul`),
sup-bound the `α`-factor (`norm_charSum_sq_le`), and bound the
`β`-mean by the single-modulus bound `sum_erase_norm_sq_le165`
applied to `β` truncated outside `T`. Compare Phase 136's averaged
`8·|S|·(N₂+Q²)·…`: single prime modulus, no constant `8`, `q` for `Q²`. -/
theorem sum_erase_bilin_norm_sq_le165 {q : ℕ} (hq : q.Prime) {S T : Finset ℕ}
    {N₂ : ℕ} (hT : T ⊆ Finset.Icc 1 N₂) (α β : ℕ → ℂ) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2)
    ≤ (S.card : ℝ) * ((N₂ : ℝ) + (q : ℝ))
        * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hSαnn : 0 ≤ ∑ m ∈ S, ‖α m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => by positivity
  have hCαnn : 0 ≤ (S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) hSαnn
  set β' : ℕ → ℂ := fun n => if n ∈ T then β n else 0 with hβ'def
  have hB_eq : ∀ χ : DirichletCharacter ℂ q,
      (∑ n ∈ Finset.Icc 1 N₂, β' n * χ (n : ZMod q))
        = ∑ n ∈ T, β n * χ (n : ZMod q) := by
    intro χ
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
  have hBmean : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2)
      ≤ ((N₂ : ℝ) + (q : ℝ)) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
    have h := sum_erase_norm_sq_le165 hq N₂ β'
    have heq : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          ‖∑ n ∈ Finset.Icc 1 N₂, β' n * χ (n : ZMod q)‖ ^ 2)
        = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 :=
      Finset.sum_congr rfl fun χ _ => by rw [hB_eq χ]
    rw [heq, hβsq_eq] at h
    exact h
  have hterm : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      ≤ ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
        * ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 := by
    intro χ _
    rw [bilinCharSum_eq_mul χ S T α β, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (norm_charSum_sq_le χ S α) (by positivity)
  calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2)
      ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
            * ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
          * (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2) := by
        simp only [← Finset.mul_sum]
    _ ≤ ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
          * (((N₂ : ℝ) + (q : ℝ)) * (∑ n ∈ T, ‖β n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hBmean hCαnn
    _ = (S.card : ℝ) * ((N₂ : ℝ) + (q : ℝ))
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by ring

/-- **Dyadic single-modulus Type-II bound:** boxes `(M,2M]`, `(N,2N]`
at prime `q`: mean `≤ M·(2N+q)·(∑|α|²)(∑|β|²)`. -/
theorem sum_erase_bilin_dyadic_le165 {q : ℕ} (hq : q.Prime) (M N : ℕ)
    (α β : ℕ → ℂ) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
        α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2)
    ≤ (M : ℝ) * (2 * (N : ℝ) + (q : ℝ))
        * (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2)
        * (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2) := by
  have hcard : (Finset.Icc (M + 1) (2 * M)).card = M := by
    rw [Nat.card_Icc]
    omega
  have hsub : Finset.Icc (N + 1) (2 * N) ⊆ Finset.Icc 1 (2 * N) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega, hx2⟩
  have h := sum_erase_bilin_norm_sq_le165 (S := Finset.Icc (M + 1) (2 * M))
    (T := Finset.Icc (N + 1) (2 * N)) (N₂ := 2 * N) hq hsub α β
  rw [hcard] at h
  have hcast : (((2 * N : ℕ)) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  rw [hcast] at h
  exact h

/-- **Vaughan-core single-modulus bound:** the `ζ`-free bilinear core
`(μ−μ_{≤u})×(Λ−Λ_{≤v})` on dyadic boxes at prime `q`:
`∑_{χ≠1} ‖∑∑ αₘβₙχ(mn)‖² ≤ M²·N·(2N+q)·(log 2N)²` for `u≤M`, `v≤N`,
`1≤N`. Coefficient-norm estimates as in Phase 136's
`typeII_dyadic_vaughanCore_mean_le`, with the single-modulus dyadic
bound above in place of the averaged sieve bound. At the central
scale `M=N=√X`, `q²≤X`, this is `≈2X²(log X)²`, a factor
`≈√X·log X` above the `UniformPsiMeanHyp165Log` target — the
sup×Parseval loss (header). -/
theorem sum_erase_bilin_vaughanCore_le165 {q : ℕ} (hq : q.Prime) {M N u v : ℕ}
    (hu : u ≤ M) (hv : v ≤ N) (hN : 1 ≤ N) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
        (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ)
          * (((ArithmeticFunction.vonMangoldt
              - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)
          * χ ((m * n : ℕ) : ZMod q)‖ ^ 2)
    ≤ (M : ℝ) ^ 2 * (N : ℝ) * (2 * (N : ℝ) + (q : ℝ))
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
  have hApos : (0 : ℝ) ≤ (M : ℝ) * (2 * (N : ℝ) + (q : ℝ)) := by positivity
  have hSβnn : 0 ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N),
      ‖(((ArithmeticFunction.vonMangoldt
          - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have h := sum_erase_bilin_dyadic_le165 hq M N
    (fun m => (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ))
    (fun n => (((ArithmeticFunction.vonMangoldt
      - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ))
  calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖∑ m ∈ Finset.Icc (M + 1) (2 * M), ∑ n ∈ Finset.Icc (N + 1) (2 * N),
          (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ)
            * (((ArithmeticFunction.vonMangoldt
                - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)
            * χ ((m * n : ℕ) : ZMod q)‖ ^ 2)
      ≤ (M : ℝ) * (2 * (N : ℝ) + (q : ℝ))
          * (∑ m ∈ Finset.Icc (M + 1) (2 * M),
              ‖(((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ)‖ ^ 2)
          * (∑ n ∈ Finset.Icc (N + 1) (2 * N),
              ‖(((ArithmeticFunction.vonMangoldt
                - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)‖ ^ 2) :=
        h
    _ ≤ (M : ℝ) * (2 * (N : ℝ) + (q : ℝ))
          * (M : ℝ) * ((N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hαsum hApos) hβsum hSβnn
          (mul_nonneg hApos (Nat.cast_nonneg M))
    _ = (M : ℝ) ^ 2 * (N : ℝ) * (2 * (N : ℝ) + (q : ℝ))
          * (Real.log (2 * (N : ℝ))) ^ 2 := by ring

/-- **Coprime-support reduction at prime `q`:** every Dirichlet
character mod `q` vanishes at `mn` when `q∣m` or `q∣n`, so a bilinear
character sum over boxes `S × T` equals the sum over the filtered
boxes of elements coprime to `q`. Thus Vaughan coefficients may be
assumed supported on `(m,q)=1` in character sums — this satisfies
single-prime kernel coprimality, but not Phase 149's averaged
hypothesis (coprime to every `d ≤ Q`). -/
theorem bilinCharSum_filter_coprime_prime165 {q : ℕ}
    (χ : DirichletCharacter ℂ q) (S T : Finset ℕ) (α β : ℕ → ℂ) :
    (∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q))
      = ∑ m ∈ S.filter (fun m : ℕ => m.Coprime q),
          ∑ n ∈ T.filter (fun n : ℕ => n.Coprime q),
            α m * β n * χ ((m * n : ℕ) : ZMod q) := by
  have hvanish : ∀ m n : ℕ, ¬ m.Coprime q ∨ ¬ n.Coprime q →
      α m * β n * χ ((m * n : ℕ) : ZMod q) = 0 := by
    intro m n h
    have e : ((m * n : ℕ) : ZMod q) = (m : ZMod q) * (n : ZMod q) :=
      Nat.cast_mul m n
    rcases h with hm | hn
    · have hz : χ (m : ZMod q) = 0 :=
        (MulChar.apply_eq_zero_iff).mpr
          (fun hunit => hm ((ZMod.isUnit_iff_coprime m q).mp hunit))
      rw [e, map_mul, hz]; simp
    · have hz : χ (n : ZMod q) = 0 :=
        (MulChar.apply_eq_zero_iff).mpr
          (fun hunit => hn ((ZMod.isUnit_iff_coprime n q).mp hunit))
      rw [e, map_mul, hz]; simp
  have hinner : ∀ m : ℕ,
      (∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q))
        = ∑ n ∈ T.filter (fun n : ℕ => n.Coprime q),
            α m * β n * χ ((m * n : ℕ) : ZMod q) := by
    intro m
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro n hnT hnF
    have hncp : ¬ n.Coprime q :=
      fun hc => hnF (Finset.mem_filter.mpr ⟨hnT, hc⟩)
    exact hvanish m n (Or.inr hncp)
  calc (∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q))
      = ∑ m ∈ S, ∑ n ∈ T.filter (fun n : ℕ => n.Coprime q),
          α m * β n * χ ((m * n : ℕ) : ZMod q) :=
        Finset.sum_congr rfl fun m _ => hinner m
    _ = ∑ m ∈ S.filter (fun m : ℕ => m.Coprime q),
          ∑ n ∈ T.filter (fun n : ℕ => n.Coprime q),
            α m * β n * χ ((m * n : ℕ) : ZMod q) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro m hmS hmF
        have hmcp : ¬ m.Coprime q :=
          fun hc => hmF (Finset.mem_filter.mpr ⟨hmS, hc⟩)
        exact Finset.sum_eq_zero fun n _ => hvanish m n (Or.inl hmcp)

/-- **Vaughan three-piece assembly (erase-sum form):** for any
truncation parameters `u v`,
`∑_{χ≠1}‖psiChi X χ‖² ≤ 3·(mean_I1 + mean_I2 + mean_II)`, by Phase 135's
`psiChi_vaughan` and `(a+b+c)² ≤ 3(a²+b²+c²)`. Together with
`sum_erase_vaughanTypeI1_norm_sq_le165` this pinpoints the remaining
pieces: saving-strength bounds for the Type-I₂ and Type-II piece
means on the right are exactly what is missing (header). -/
theorem sum_erase_psiChi_norm_sq_le_three165 {q : ℕ} (u v X : ℕ) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖psiChi X χ‖ ^ 2)
      ≤ 3 * ((∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2)
          + (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖ ^ 2)
          + (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2)) := by
  have hpoint : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖psiChi X χ‖ ^ 2
        ≤ 3 * (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2
          + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖ ^ 2
          + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2) := by
    intro χ _
    rw [psiChi_vaughan u v X χ]
    have htri : ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ
          + psiChiOf (fun n => vaughanTypeI2 u v n) X χ
          + psiChiOf (fun n => vaughanTypeII u v n) X χ‖
        ≤ ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖
          + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖
          + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ
            + psiChiOf (fun n => vaughanTypeI2 u v n) X χ
            + psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2
        ≤ (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖
            + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖
            + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 3 * (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2
            + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖ ^ 2
            + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2) := by
          nlinarith [sq_nonneg (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖
              - ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖),
            sq_nonneg (‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖
              - ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖),
            sq_nonneg (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖
              - ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖)]
  calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChi X χ‖ ^ 2)
      ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          3 * (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2
            + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖ ^ 2
            + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2) :=
        Finset.sum_le_sum hpoint
    _ = 3 * ((∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2)
          + (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖ ^ 2)
          + (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- **Conditional ψ bound under `UniformPsiMeanHyp165Log`:**
`ψ(X;q,a) ≤ 12X/φ(q) + √C·X·√(log(X+2))/φ(q)`, by Phase 164's general
assembly `psiAP_le_of_erase_normSq_le164` at
`B = C·X²·log(X+2)/φ(q)`. The `√log` factor is the exact loss against
Brun–Titchmarsh from the log¹ hypothesis. -/
theorem psiAP_le_of_uniformPsiMeanHyp165Log165 {C : ℝ} (hC : 0 ≤ C)
    (hmean : UniformPsiMeanHyp165Log C) {q X a : ℕ} (hq : q.Prime)
    (hX : 2 ≤ X) (hqX : (q : ℝ) ^ 2 ≤ (X : ℝ)) (ha : a.Coprime q) :
    psiAP X q a ≤ 12 * (X : ℝ) / (q.totient : ℝ)
      + Real.sqrt C * (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
        / (q.totient : ℝ) := by
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hL2nn : (0 : ℝ) ≤ Real.log ((X : ℝ) + 2) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    linarith
  have hB : (0 : ℝ) ≤ C * (X : ℝ) ^ 2 * Real.log ((X : ℝ) + 2)
      / (q.totient : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg hC (by positivity)) hL2nn) hφpos.le
  have h := psiAP_le_of_erase_normSq_le164 hq hX ha hB
    (hmean X q hq hX hqX)
  have hsqrt_eq : Real.sqrt ((q.totient : ℝ)
        * (C * (X : ℝ) ^ 2 * Real.log ((X : ℝ) + 2) / (q.totient : ℝ)))
      = Real.sqrt C * (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2)) := by
    have heq : (q.totient : ℝ)
        * (C * (X : ℝ) ^ 2 * Real.log ((X : ℝ) + 2) / (q.totient : ℝ))
        = C * ((X : ℝ) ^ 2 * Real.log ((X : ℝ) + 2)) := by field_simp
    rw [heq, Real.sqrt_mul hC]
    have h2 : Real.sqrt ((X : ℝ) ^ 2 * Real.log ((X : ℝ) + 2))
        = (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2)) := by
      rw [Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg X) 2),
        Real.sqrt_sq (Nat.cast_nonneg X)]
    rw [h2]
    ring
  rw [hsqrt_eq] at h
  exact h

/-- **Conditional ψ bound under the square-log weakening**
`UniformPsiMeanHyp165LogSq`: `ψ(X;q,a) ≤ 12X/φ(q) + √C·X·log(X+2)/φ(q)`. -/
theorem psiAP_le_of_uniformPsiMeanHyp165LogSq165 {C : ℝ} (hC : 0 ≤ C)
    (hmean : UniformPsiMeanHyp165LogSq C) {q X a : ℕ} (hq : q.Prime)
    (hX : 2 ≤ X) (hqX : (q : ℝ) ^ 2 ≤ (X : ℝ)) (ha : a.Coprime q) :
    psiAP X q a ≤ 12 * (X : ℝ) / (q.totient : ℝ)
      + Real.sqrt C * (X : ℝ) * Real.log ((X : ℝ) + 2)
        / (q.totient : ℝ) := by
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hL2nn : (0 : ℝ) ≤ Real.log ((X : ℝ) + 2) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    linarith
  have hB : (0 : ℝ) ≤ C * (X : ℝ) ^ 2 * (Real.log ((X : ℝ) + 2)) ^ 2
      / (q.totient : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg hC (by positivity)) (by positivity))
      hφpos.le
  have h := psiAP_le_of_erase_normSq_le164 hq hX ha hB
    (hmean X q hq hX hqX)
  have hsqrt_eq : Real.sqrt ((q.totient : ℝ)
        * (C * (X : ℝ) ^ 2 * (Real.log ((X : ℝ) + 2)) ^ 2
          / (q.totient : ℝ)))
      = Real.sqrt C * (X : ℝ) * Real.log ((X : ℝ) + 2) := by
    have heq : (q.totient : ℝ)
        * (C * (X : ℝ) ^ 2 * (Real.log ((X : ℝ) + 2)) ^ 2
          / (q.totient : ℝ))
        = C * ((X : ℝ) ^ 2 * (Real.log ((X : ℝ) + 2)) ^ 2) := by field_simp
    rw [heq, Real.sqrt_mul hC]
    have h2 : Real.sqrt ((X : ℝ) ^ 2 * (Real.log ((X : ℝ) + 2)) ^ 2)
        = (X : ℝ) * Real.log ((X : ℝ) + 2) := by
      rw [Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg X) 2),
        Real.sqrt_sq (Nat.cast_nonneg X), Real.sqrt_sq hL2nn]
    rw [h2]
    ring
  rw [hsqrt_eq] at h
  exact h

/-- **Conditional π bound under `UniformPsiMeanHyp165Log` (exact
form):** `π(X;q,a) ≤ √X + 24X/(φ·log X)
  + 2√C·X·√(log(X+2))/(φ·log X)`. -/
theorem piAP_le_of_uniformPsiMeanHyp165Log165 {C : ℝ} (hC : 0 ≤ C)
    (hmean : UniformPsiMeanHyp165Log C) {q X a : ℕ} (hq : q.Prime)
    (hX : 2 ≤ X) (hqX : (q : ℝ) ^ 2 ≤ (X : ℝ)) (ha : a.Coprime q) :
    (piAP X q a : ℝ) ≤ Real.sqrt (X : ℝ)
      + 24 * (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
      + 2 * Real.sqrt C * (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
        / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpsi := psiAP_le_of_uniformPsiMeanHyp165Log165 hC hmean hq hX hqX ha
  have hpi := piAP_le_of_psiAP_le hX hpsi
  have e1 : (12 * (X : ℝ) / (q.totient : ℝ)) / ((1 / 2) * Real.log (X : ℝ))
      = 24 * (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
    field_simp [hφpos.ne', hlogpos.ne']
    ring
  have e2 : (Real.sqrt C * (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
        / (q.totient : ℝ)) / ((1 / 2) * Real.log (X : ℝ))
      = 2 * Real.sqrt C * (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
        / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
    field_simp [hφpos.ne', hlogpos.ne']
  refine hpi.trans_eq ?_
  rw [add_div, e1, e2]
  ring

/-- **Conditional BT-shaped headline under `UniformPsiMeanHyp165Log`
(with `√log` loss), existential form:** there is
`C' = √2·(25 + 2√C)` such that for prime `q`, `2≤X`, `q²≤X`,
`(a,q)=1` and `φ(q)·log X ≤ √X`:
`π(X;q,a) ≤ C'·X/(φ(q)·√(log X))`. The hypothesis is named, not
discharged (see header). -/
theorem uniformBT_prime_of_uniformPsiMeanHyp165Log165_ex
    (h : ∃ C : ℝ, 0 ≤ C ∧ UniformPsiMeanHyp165Log C) :
    ∃ C' : ℝ, ∀ X q a : ℕ, q.Prime → 2 ≤ X → (q : ℝ) ^ 2 ≤ (X : ℝ) →
      a.Coprime q → (q.totient : ℝ) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) →
      (piAP X q a : ℝ) ≤ C' * (X : ℝ)
        / ((q.totient : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
  obtain ⟨C, hC, hmean⟩ := h
  refine ⟨Real.sqrt 2 * (25 + 2 * Real.sqrt C),
    fun X q a hq hX hqX ha hrange => ?_⟩
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hpi := piAP_le_of_uniformPsiMeanHyp165Log165 hC hmean hq hX hqX ha
  have hsqrt_le : Real.sqrt (X : ℝ)
      ≤ (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hφpos hlogpos)]
    calc Real.sqrt (X : ℝ) * ((q.totient : ℝ) * Real.log (X : ℝ))
        ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left hrange (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt hXnn
  have hlog4 : (1 : ℝ) ≤ Real.log ((X : ℝ) + 2) := by
    have h4le : (4 : ℝ) ≤ (X : ℝ) + 2 := by linarith [hX2]
    have hmono : Real.log 4 ≤ Real.log ((X : ℝ) + 2) :=
      Real.log_le_log (by norm_num) h4le
    have hlog4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have e : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [e, Real.log_pow]
      norm_num
    have h2gt := Real.log_two_gt_d9
    linarith [hmono, hlog4eq, h2gt]
  have hL2ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log ((X : ℝ) + 2)) := by
    have hle := Real.sqrt_le_sqrt hlog4
    rwa [Real.sqrt_one] at hle
  have hXleZ : (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
      ≤ (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
        / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ (mul_pos hφpos hlogpos).le
    calc (X : ℝ) = (X : ℝ) * 1 := (mul_one _).symm
      _ ≤ (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hL2ge1 hXnn
  have htermX : Real.sqrt (X : ℝ)
      ≤ (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
        / ((q.totient : ℝ) * Real.log (X : ℝ)) :=
    hsqrt_le.trans hXleZ
  have hterm1 : 24 * (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
      ≤ 24 * ((X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
        / ((q.totient : ℝ) * Real.log (X : ℝ))) := by
    have e : 24 * (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        = 24 * ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hXleZ (by norm_num)
  have hterm2 : 2 * Real.sqrt C * (X : ℝ)
        * Real.sqrt (Real.log ((X : ℝ) + 2))
        / ((q.totient : ℝ) * Real.log (X : ℝ))
      = (2 * Real.sqrt C) * ((X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
        / ((q.totient : ℝ) * Real.log (X : ℝ))) := by ring
  have hC'nn : (0 : ℝ) ≤ 25 + 2 * Real.sqrt C := by
    linarith [Real.sqrt_nonneg C]
  have hsum : (piAP X q a : ℝ)
      ≤ (25 + 2 * Real.sqrt C) * ((X : ℝ)
        * Real.sqrt (Real.log ((X : ℝ) + 2))
        / ((q.totient : ℝ) * Real.log (X : ℝ))) := by
    have heq : (25 + 2 * Real.sqrt C) * ((X : ℝ)
          * Real.sqrt (Real.log ((X : ℝ) + 2))
          / ((q.totient : ℝ) * Real.log (X : ℝ)))
        = ((X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
            / ((q.totient : ℝ) * Real.log (X : ℝ)))
          + 24 * ((X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
            / ((q.totient : ℝ) * Real.log (X : ℝ)))
          + (2 * Real.sqrt C) * ((X : ℝ)
            * Real.sqrt (Real.log ((X : ℝ) + 2))
            / ((q.totient : ℝ) * Real.log (X : ℝ))) := by ring
    refine hpi.trans ?_
    rw [heq]
    linarith [htermX, hterm1, hterm2]
  have hcoeff : Real.sqrt (Real.log ((X : ℝ) + 2))
        / Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hlogpos)]
    have hle : Real.log ((X : ℝ) + 2) ≤ 2 * Real.log (X : ℝ) := by
      have hle2 : (X : ℝ) + 2 ≤ (X : ℝ) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hX2) hXnn, hX2]
      calc Real.log ((X : ℝ) + 2) ≤ Real.log ((X : ℝ) ^ 2) :=
            Real.log_le_log (by linarith [hXnn]) hle2
        _ = 2 * Real.log (X : ℝ) := by
            rw [Real.log_pow]
            norm_num
    calc Real.sqrt (Real.log ((X : ℝ) + 2))
        ≤ Real.sqrt (2 * Real.log (X : ℝ)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ)) :=
          Real.sqrt_mul (by norm_num) _
  have hconv : (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
        / ((q.totient : ℝ) * Real.log (X : ℝ))
      ≤ Real.sqrt 2 * ((X : ℝ)
        / ((q.totient : ℝ) * Real.sqrt (Real.log (X : ℝ)))) := by
    have heqZ : (Real.sqrt (Real.log ((X : ℝ) + 2))
          / Real.sqrt (Real.log (X : ℝ)))
          * ((X : ℝ) / ((q.totient : ℝ) * Real.sqrt (Real.log (X : ℝ))))
        = (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
          / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
      calc (Real.sqrt (Real.log ((X : ℝ) + 2))
            / Real.sqrt (Real.log (X : ℝ)))
            * ((X : ℝ) / ((q.totient : ℝ) * Real.sqrt (Real.log (X : ℝ))))
          = ((X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2)))
            / ((q.totient : ℝ)
              * (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)))) := by
            field_simp [hφpos.ne', (Real.sqrt_pos.mpr hlogpos).ne']
        _ = (X : ℝ) * Real.sqrt (Real.log ((X : ℝ) + 2))
            / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
            rw [Real.mul_self_sqrt hlogpos.le]
    rw [← heqZ]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  calc (piAP X q a : ℝ)
      ≤ (25 + 2 * Real.sqrt C) * ((X : ℝ)
        * Real.sqrt (Real.log ((X : ℝ) + 2))
        / ((q.totient : ℝ) * Real.log (X : ℝ))) := hsum
    _ ≤ (25 + 2 * Real.sqrt C) * (Real.sqrt 2 * ((X : ℝ)
        / ((q.totient : ℝ) * Real.sqrt (Real.log (X : ℝ))))) :=
        mul_le_mul_of_nonneg_left hconv hC'nn
    _ = (Real.sqrt 2 * (25 + 2 * Real.sqrt C)) * (X : ℝ)
        / ((q.totient : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by ring

/-- **Unconditional prime-modulus π bound, cleaned (constant `10`):**
for prime `q`, `(a,q)=1`, `2≤X`, `q²≤X`:
`π(X;q,a) ≤ √X + 24X/(φ·log X) + 10X/(√φ·√(log X))`, from the
unconditional mean `sum_erase_psiChi_norm_sq_le_sq165` (bound
`24X²log X`) via Phase 164's assembly. This improves Phase 164's
constant `28` (from the averaged large sieve at `Q=q`) but retains
the `√φ(q)` loss: it is **not** Brun–Titchmarsh. -/
theorem piAP_le_prime_sq_le165 {q X a : ℕ} (hq : q.Prime) (hX : 2 ≤ X)
    (ha : a.Coprime q) (hqX : (q : ℝ) ^ 2 ≤ (X : ℝ)) :
    (piAP X q a : ℝ) ≤ Real.sqrt (X : ℝ)
      + 24 * (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
      + 10 * (X : ℝ) / (Real.sqrt (q.totient : ℝ)
          * Real.sqrt (Real.log (X : ℝ))) := by
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hBnn : (0 : ℝ) ≤ 24 * (X : ℝ) ^ 2 * Real.log (X : ℝ) := by positivity
  have hpsi0 := psiAP_le_of_erase_normSq_le164 hq hX ha hBnn
    (sum_erase_psiChi_norm_sq_le_sq165 hq hX hqX)
  have hsqrt24 : Real.sqrt 24 ≤ 5 := by
    have h : Real.sqrt (24 : ℝ) ≤ Real.sqrt (5 ^ 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] at h
  have hsqrt_bound : Real.sqrt ((q.totient : ℝ)
        * (24 * (X : ℝ) ^ 2 * Real.log (X : ℝ))) / (q.totient : ℝ)
      ≤ 5 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
        / Real.sqrt (q.totient : ℝ) := by
    have h2 : Real.sqrt (24 * (X : ℝ) ^ 2 * Real.log (X : ℝ))
        = Real.sqrt 24 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hXnn]
    have heq_sqrt : Real.sqrt ((q.totient : ℝ)
          * (24 * (X : ℝ) ^ 2 * Real.log (X : ℝ)))
        = Real.sqrt (q.totient : ℝ)
          * (Real.sqrt 24 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
      rw [Real.sqrt_mul hφpos.le, h2]
    rw [heq_sqrt]
    have hφsqrt : (q.totient : ℝ)
        = Real.sqrt (q.totient : ℝ) * Real.sqrt (q.totient : ℝ) :=
      (Real.mul_self_sqrt hφpos.le).symm
    calc Real.sqrt (q.totient : ℝ)
          * (Real.sqrt 24 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ)))
          / (q.totient : ℝ)
        = (Real.sqrt 24 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ)))
          / Real.sqrt (q.totient : ℝ) := by
          nth_rewrite 2 [hφsqrt]
          exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr hφpos).ne'
      _ ≤ 5 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
          / Real.sqrt (q.totient : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          calc Real.sqrt 24 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
              = Real.sqrt 24 * ((X : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
                ring
            _ ≤ 5 * ((X : ℝ) * Real.sqrt (Real.log (X : ℝ))) :=
                mul_le_mul_of_nonneg_right hsqrt24
                  (mul_nonneg hXnn (Real.sqrt_nonneg _))
            _ = 5 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by ring
  have hpsi : psiAP X q a ≤ 12 * (X : ℝ) / (q.totient : ℝ)
      + 5 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
        / Real.sqrt (q.totient : ℝ) :=
    hpsi0.trans (add_le_add le_rfl hsqrt_bound)
  have hpi := piAP_le_of_psiAP_le hX hpsi
  have e1 : (12 * (X : ℝ) / (q.totient : ℝ)) / ((1 / 2) * Real.log (X : ℝ))
      = 24 * (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
    field_simp [hφpos.ne', hlogpos.ne']
    ring
  have e2 : (5 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
          / Real.sqrt (q.totient : ℝ)) / ((1 / 2) * Real.log (X : ℝ))
      = 10 * (X : ℝ) / (Real.sqrt (q.totient : ℝ)
          * Real.sqrt (Real.log (X : ℝ))) := by
    have hsqrtL : Real.sqrt (Real.log (X : ℝ))
        * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
      Real.mul_self_sqrt hlogpos.le
    have hLs : Real.sqrt (Real.log (X : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr hlogpos).ne'
    calc (5 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
            / Real.sqrt (q.totient : ℝ)) / ((1 / 2) * Real.log (X : ℝ))
        = 10 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
            / (Real.sqrt (q.totient : ℝ) * Real.log (X : ℝ)) := by
          field_simp [(Real.sqrt_pos.mpr hφpos).ne', hlogpos.ne']
          ring
      _ = 10 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
            / ((Real.sqrt (q.totient : ℝ) * Real.sqrt (Real.log (X : ℝ)))
              * Real.sqrt (Real.log (X : ℝ))) := by
          congr 1
          conv_lhs => rw [← hsqrtL]
          ring
      _ = 10 * (X : ℝ) / (Real.sqrt (q.totient : ℝ)
            * Real.sqrt (Real.log (X : ℝ))) :=
          mul_div_mul_right _ _ hLs
  refine hpi.trans_eq ?_
  rw [add_div, e1, e2]
  ring

end ProofGen.Erdos479
