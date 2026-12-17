module

public import ProofGen.Erdos479.Phase135BrunTitchmarsh
public import ProofGen.Erdos479.Phase149Mertens
public import ProofGen.Erdos479.Phase163Perron

/-!
# Erdős Problem 479: Phase 164 — Uniform Brun–Titchmarsh gate

**Gate outcome (read first).** The unconditional uniform Brun–Titchmarsh
theorem `π(X; q, a) ≤ C·X/(φ(q)·log X)` in the full range is **not**
proved here, and the component inventory below shows it does not follow
from the available pieces by the character-sum route. What is proved:

* **Tier (B) — conditional BT, prime modulus, explicit range.**
  Under the named single-modulus mean hypothesis
  `UniformPsiMeanHyp164 C` (below), for prime `q`, `(a,q)=1`, `2≤X`,
  `q²≤X` and `φ(q)·log X ≤ √X`:
  `π(X; q, a) ≤ C'·X/(φ(q)·log X)` with `C' = 2(12+√C)+1`
  (`uniformBT_prime_of_uniformPsiMeanHyp164Ex`). All assembly steps
  (character decomposition for prime modulus, principal term, √X
  small-primes split) are unconditional, from Phase 135.
* **Tier (C) — unconditional subrange forms.** (i) A cleaned-up explicit
  form of Phase 135's prime bound in the range `q²≤X`
  (`piAP_le_prime_of_sq_le164`), exhibiting the exact `√φ(q)·√(log X)`
  loss term `28X/(√φ(q)·√(log X))` against the BT main term.
  (ii) Genuine BT-shaped bounds when `φ(q) ≤ K` is bounded
  (`piAP_le_uniformBT_of_totient_le164`), from the trivial bound.
* **Quantified `X₀(ε)` from Phase 163's rate**
  (`exists_mertens_X0_exp_bound163`): from
  `|M(N)| ≤ C·N/(log N)^{1/3}` one may take
  `X₀(ε) ≲ N₀ + exp((C/ε)³) + exp 1 + 2` with
  `|M(x)| ≤ εx` for `x ≥ X₀(ε)` — the precise ε-quantification of
  Phase 149's Mertens input. In particular `ε = (log X)^{-1/3}`
  forces `X₀ ≈ exp((log X))`-scale (`(C/ε)³ = C³log X`, i.e.
  `X₀ ≈ X^{C³}`), so a *fixed* ε (hence fixed `X₀(ε)`) is the only
  usable choice in a BT assembly; the `(X₀+1)·Q` term of Phase 149 is
  then a constant coefficient, not the obstruction. The obstruction
  is item (iii) below.

## Component inventory (exact names)

*Phase 135* (`Phase135BrunTitchmarsh`): `piAP X q a` (the
`π(X; q, a)` counting function, a `ℕ` cast to `ℝ` in conclusions),
`psiAP`, `psiChi`, `vaughan_identity` / `vaughan_identity_apply`,
`psiChi_vaughan`, `psiAP_eq_sum_char` (prime modulus not required for
the decomposition itself; `IsUnit (a : ZMod q)` suffices),
`sum_prim_psiChi_norm_sq_le` (mean `≤ 96(X+Q²)X log X`),
`psiAP_le_prime` / `piAP_le_prime` (prime modulus, `√φ` loss),
`piAP_le_of_psiAP_le` (conversion `π ≤ √X + ψ/((1/2)log X)`),
`piAP_le_trivial`, `sum_vonMangoldt_Icc_le` (`≤12X`),
`sum_prim_vaughanTypeI1_le` (weak Type-I₁ mean only).

*Phase 136* (`typeII_dyadic_mean_le_of_sq_le`): dyadic bound
`24·M·N·(Σ|α|²)(Σ|β|²)` when `Q²≤N`;
`typeII_dyadic_vaughanCore_mean_le`: the ζ-free bilinear core on
independent boxes, *without* the `*ζ` convolution and without the
`mn ≤ X` cutoff — not the full Vaughan Type-II piece.

*Phase 148/149*: `primKernel_eq_mertens`,
`typeII_central_bound_of_mertens_input` (kernel assembly accepting any
Mertens input `E`), `typeII_central_bound_epsilon_merged`: dyadic
bound on **coprime support** (every `m∈(M,2M]`, `n∈(N,2N]` coprime to
every `d≤Q`) with coefficient
`ε·Q·(4MN·H_Q + 2Q(M+N) + Q(Q+1)/2) + (X₀+1)·Q·(4MN + …)`.
Quantifier audit of Phase 149: the exported statement of
`typeII_central_bound_epsilon` has `∃ X0` *after* `Q M N α β`, but
its proof obtains `X0` from `mertensSum_norm_le_epsilon`, whose form
is `∀ ε>0, ∃ X0, ∀ Q d, X0 ≤ Q/d → ‖M_Q(d)‖ ≤ ε·(Q/d)` — uniform in
`Q, d`, depending only on `ε`. Phase 163's rate quantifies it as
`X₀(ε) ≲ exp((C/ε)³)` (proved above). No lower bound `M,N ≥ X₀` is
required by Phase 149 (the tail `Q/d < X₀` is kept trivial).

*Phase 133*: `largeSieve_prim_sharp` (constant `8`).

*Phase 163*: `exists_mertensReal_abs_le_div_log_rpow_v3_corrected163`:
`∃ Cd2 K C, ∃ N0, 1≤Cd2 ∧ 0<K ∧ ∀ N≥N0, |mertensReal N| ≤
C·N/(log N)^{1/3}`.

## Why (A) does not close from these components

1. **Missing Vaughan piece estimates.** Phase 135 proves only the
   weak Type-I₁ mean bound. The saving-strength Type-I₂ bound and the
   full Type-II bound for `(μ−μ≤u)*(Λ−Λ≤v)*ζ` with the `mn≤X` cutoff
   are absent: Phase 136's core is ζ-free with independent boxes;
   Phase 148/149 treat a single bilinear dyadic box.
2. **Coprime support.** Phase 148/149 require all box elements coprime
   to every `d≤Q`. Vaughan coefficients are supported on all integers
   (resp. prime powers), so the hypothesis fails on genuine dyadic
   boxes unless the pieces are first restricted to `Q`-rough numbers,
   a further decomposition not formalised.
3. **Averaged vs single modulus (the decisive loss).** Every mean
   bound above is summed over `q≤Q`. Extracting one prime modulus
   `q=Q` and applying Cauchy–Schwarz over its `φ(q)` characters gives
   (Phase 135's computation) a non-principal contribution
   `√(Mean_q/φ(q))`. Even an ideal BV-strength averaged bound
   `Mean ≤ C_ε·X²·(log X)^B` yields per-modulus error
   `≪ X·√((log X)^B/φ(q))`, which exceeds the BT main term `X/φ(q)`
   by `√φ(q)·(log X)^{B/2}`. Per-modulus BT with the `φ(q)`
   denominator therefore needs a *single-modulus* mean bound of the
   shape `Σ_{χ≠1}|ψ(X,χ)|² ≪ X²/φ(q)` — this is exactly
   `UniformPsiMeanHyp164`, or an upper-bound sieve majorant, neither
   of which is in Mathlib or the previous phases. (Phase 149's
   `ε·Q·log Q + (X₀+1)·Q` coefficient, with fixed ε, is consistent
   with an averaged bound of this shape only after items 1–2 are
   supplied; it does not by itself give the single-modulus bound.)
4. **General modulus.** Phase 135's assembly is prime-modulus
   (non-principal = primitive). For composite `q` the conductor
   grouping and the `(n,q)>1` correction are absent; the Tier (B)
   headline is therefore stated for prime `q` only. The downstream
   consumer `UniformSplitPrimeUpperHypFour` (Phases 95/98, cf. the
   split characterization of Phase 128 and tail counts of Phase 129)
   is **not** discharged here, and neither are
   `AveragedChebotarevHypFour`, `SecondMomentHypFour`, or `AbcPow10`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **The missing uniform estimate (Tier B hypothesis).** Single
prime-modulus mean bound for `ψ(X, χ)`: for prime `q` with `q²≤X`,
`∑_{χ≠1} ‖ψ(X,χ)‖² ≤ C·X²/φ(q)`. This is the exact input that the
Cauchy–Schwarz extraction of Phase 135 needs (with `B = C·X²/φ(q)` in
place of its `96(X+q²)X log X`), and it is *not* supplied by the
averaged-over-`q≤Q` bounds of Phases 136/148/149 (see header, item 3).
`psiChi` is Phase 135's `ψ(X, χ) = ∑_{n≤X} Λ(n)χ(n)`. -/
def UniformPsiMeanHyp164 (C : ℝ) : Prop :=
  ∀ X q : ℕ, q.Prime → 2 ≤ X → (q : ℝ) ^ 2 ≤ (X : ℝ) →
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖psiChi X χ‖ ^ 2)
      ≤ C * (X : ℝ) ^ 2 / (q.totient : ℝ)

/-- **General-mean assembly:** if the non-principal character sum at a
prime modulus satisfies `∑_{χ≠1}‖ψ(X,χ)‖² ≤ B`, then
`ψ(X; q, a) ≤ 12X/φ(q) + √(φ(q)·B)/φ(q)`. This is Phase 135's
`psiAP_le_prime` proof with the averaged mean bound replaced by the
single-modulus input `B`; the principal term (`≤12X`, Chebyshev via
Phase 135) and the character decomposition are unconditional. -/
theorem psiAP_le_of_erase_normSq_le164 {q X a : ℕ} {B : ℝ} (hq : q.Prime)
    (hX : 2 ≤ X) (ha : a.Coprime q) (_hB : 0 ≤ B)
    (hmean : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖psiChi X χ‖ ^ 2) ≤ B) :
    psiAP X q a ≤ 12 * (X : ℝ) / (q.totient : ℝ)
      + Real.sqrt ((q.totient : ℝ) * B) / (q.totient : ℝ) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have haunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hφposℕ : 0 < q.totient := Nat.totient_pos.mpr hq.pos
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hφposℕ
  have hX1 : 1 ≤ X := by omega
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [Fintype.card_eq_nat_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hprinc : ‖psiChi X (1 : DirichletCharacter ℂ q)‖ ≤ 12 * (X : ℝ) :=
    (psiChi_norm_le X (1 : DirichletCharacter ℂ q)).trans
      (sum_vonMangoldt_Icc_le X hX1)
  have hcard_erase : ((Finset.univ.erase
        (1 : DirichletCharacter ℂ q)).card : ℝ) ≤ (q.totient : ℝ) := by
    have hc1 : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card
        = Fintype.card (DirichletCharacter ℂ q) - 1 :=
      Finset.card_erase_of_mem (Finset.mem_univ _)
    rw [hcard] at hc1
    rw [hc1]
    exact_mod_cast Nat.sub_le q.totient 1
  have hsq : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChi X χ‖) ^ 2
      ≤ (q.totient : ℝ) * B := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.erase (1 : DirichletCharacter ℂ q))
      (fun _ => (1 : ℝ)) (fun χ => ‖psiChi X χ‖)
    have hcard_sq : (∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (1 : ℝ) ^ 2)
        ≤ (q.totient : ℝ) := by
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hcard_erase
    calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖psiChi X χ‖) ^ 2
        = (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            (1 : ℝ) * ‖psiChi X χ‖) ^ 2 := by simp
      _ ≤ (∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              (1 : ℝ) ^ 2)
            * (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                ‖psiChi X χ‖ ^ 2) := hcs
      _ ≤ (q.totient : ℝ) * B :=
          mul_le_mul hcard_sq hmean
            (Finset.sum_nonneg fun χ _ => by positivity) hφpos.le
  have herase_sqrt : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChi X χ‖)
      ≤ Real.sqrt ((q.totient : ℝ) * B) := by
    have hnn : 0 ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChi X χ‖ :=
      Finset.sum_nonneg fun χ _ => norm_nonneg _
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnn] at h
  have hsum_bound : ‖∑ χ : DirichletCharacter ℂ q,
        (starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ‖
      ≤ 12 * (X : ℝ) + Real.sqrt ((q.totient : ℝ) * B) := by
    have hsplit : (∑ χ : DirichletCharacter ℂ q, ‖psiChi X χ‖)
        = ‖psiChi X (1 : DirichletCharacter ℂ q)‖
          + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              ‖psiChi X χ‖ :=
      (Finset.add_sum_erase Finset.univ (fun χ => ‖psiChi X χ‖)
        (Finset.mem_univ _)).symm
    calc ‖∑ χ : DirichletCharacter ℂ q,
            (starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ‖
        ≤ ∑ χ : DirichletCharacter ℂ q,
            ‖(starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖psiChi X χ‖ := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul, Complex.norm_conj]
          have h1 : ‖χ (a : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          have hnn : 0 ≤ ‖psiChi X χ‖ := norm_nonneg _
          calc ‖χ (a : ZMod q)‖ * ‖psiChi X χ‖ ≤ 1 * ‖psiChi X χ‖ :=
                mul_le_mul_of_nonneg_right h1 hnn
            _ = ‖psiChi X χ‖ := one_mul _
      _ = ‖psiChi X (1 : DirichletCharacter ℂ q)‖
          + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              ‖psiChi X χ‖ := hsplit
      _ ≤ 12 * (X : ℝ) + Real.sqrt ((q.totient : ℝ) * B) :=
          add_le_add hprinc herase_sqrt
  calc psiAP X q a = ‖((psiAP X q a : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (psiAP_nonneg X q a)]
    _ = ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          (starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ‖ := by
        rw [psiAP_eq_sum_char haunit X]
    _ = (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q,
          (starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (q.totient : ℝ)⁻¹ * (12 * (X : ℝ)
          + Real.sqrt ((q.totient : ℝ) * B)) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = 12 * (X : ℝ) / (q.totient : ℝ)
          + Real.sqrt ((q.totient : ℝ) * B) / (q.totient : ℝ) := by
        rw [mul_add, div_eq_inv_mul, div_eq_inv_mul]

/-- **Tier (B) ψ-bound:** under `UniformPsiMeanHyp164 C` (with `C ≥ 0`),
for prime `q`, `q²≤X`, `(a,q)=1`:
`ψ(X; q, a) ≤ (12+√C)·X/φ(q)`. -/
theorem psiAP_le_of_uniformPsiMeanHyp164 {C : ℝ} (hC : 0 ≤ C)
    (hmean : UniformPsiMeanHyp164 C) {q X a : ℕ} (hq : q.Prime) (hX : 2 ≤ X)
    (hqX : (q : ℝ) ^ 2 ≤ (X : ℝ)) (ha : a.Coprime q) :
    psiAP X q a ≤ (12 + Real.sqrt C) * (X : ℝ) / (q.totient : ℝ) := by
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hB : (0 : ℝ) ≤ C * (X : ℝ) ^ 2 / (q.totient : ℝ) := by positivity
  have h := psiAP_le_of_erase_normSq_le164 hq hX ha hB
    (hmean X q hq hX hqX)
  have hsqrt_eq : Real.sqrt ((q.totient : ℝ)
        * (C * (X : ℝ) ^ 2 / (q.totient : ℝ)))
      = Real.sqrt C * (X : ℝ) := by
    have heq : (q.totient : ℝ) * (C * (X : ℝ) ^ 2 / (q.totient : ℝ))
        = C * (X : ℝ) ^ 2 := by field_simp
    rw [heq, Real.sqrt_mul hC, Real.sqrt_sq (by positivity)]
  rw [hsqrt_eq] at h
  refine h.trans_eq ?_
  field_simp

/-- **Tier (B) π-bound with explicit `√X` term:** under
`UniformPsiMeanHyp164 C`, for prime `q`, `q²≤X`, `(a,q)=1`:
`π(X; q, a) ≤ √X + 2(12+√C)·X/(φ(q)·log X)`. -/
theorem piAP_le_of_uniformPsiMeanHyp164 {C : ℝ} (hC : 0 ≤ C)
    (hmean : UniformPsiMeanHyp164 C) {q X a : ℕ} (hq : q.Prime) (hX : 2 ≤ X)
    (hqX : (q : ℝ) ^ 2 ≤ (X : ℝ)) (ha : a.Coprime q) :
    (piAP X q a : ℝ) ≤ Real.sqrt (X : ℝ)
      + 2 * (12 + Real.sqrt C) * (X : ℝ)
          / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpsi := psiAP_le_of_uniformPsiMeanHyp164 hC hmean hq hX hqX ha
  have hpi := piAP_le_of_psiAP_le hX hpsi
  refine hpi.trans_eq ?_
  congr 1
  field_simp

/-- **Tier (B) headline — uniform Brun–Titchmarsh (prime modulus,
explicit range), conditional on `UniformPsiMeanHyp164Ex`.** There is a
constant `C' = 2(12+√C)+1 ≥ 1` such that for all prime `q`, `2≤X`,
`q²≤X`, `(a,q)=1` and `φ(q)·log X ≤ √X`:
`π(X; q, a) ≤ C'·X/(φ(q)·log X)`. The range condition
`φ(q)·log X ≤ √X` is what absorbs Phase 135's `√X` split term; it is
implied by `q·log X ≤ √X`. -/
theorem uniformBT_prime_of_uniformPsiMeanHyp164Ex
    (h : ∃ C : ℝ, 0 ≤ C ∧ UniformPsiMeanHyp164 C) :
    ∃ C' : ℝ, ∀ X q a : ℕ, q.Prime → 2 ≤ X → (q : ℝ) ^ 2 ≤ (X : ℝ) →
      a.Coprime q → (q.totient : ℝ) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) →
      (piAP X q a : ℝ) ≤ C' * (X : ℝ)
        / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
  obtain ⟨C, hC, hmean⟩ := h
  refine ⟨2 * (12 + Real.sqrt C) + 1, fun X q a hq hX hqX ha hrange => ?_⟩
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpi := piAP_le_of_uniformPsiMeanHyp164 hC hmean hq hX hqX ha
  have hsqrt_le : Real.sqrt (X : ℝ)
      ≤ (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hφpos hlogpos)]
    calc Real.sqrt (X : ℝ) * ((q.totient : ℝ) * Real.log (X : ℝ))
        ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left hrange (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt (by positivity)
  have hYnn : (0 : ℝ) ≤ (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
    positivity
  refine hpi.trans ?_
  have heq1 : 2 * (12 + Real.sqrt C) * (X : ℝ)
        / ((q.totient : ℝ) * Real.log (X : ℝ))
      = (2 * (12 + Real.sqrt C))
        * ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))) := by ring
  have heq2 : (2 * (12 + Real.sqrt C) + 1) * (X : ℝ)
        / ((q.totient : ℝ) * Real.log (X : ℝ))
      = (2 * (12 + Real.sqrt C) + 1)
        * ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))) := by ring
  rw [heq1, heq2]
  linarith [hsqrt_le]

/-- **Tier (C)(i) — cleaned unconditional prime bound in the range
`q²≤X`:** for prime `q`, `(a,q)=1`, `2≤X`, `q²≤X`:
`π(X; q, a) ≤ √X + 24X/(φ(q)·log X) + 28X/(√φ(q)·√(log X))`.
This is Phase 135's `piAP_le_prime` with `X+q²≤2X` absorbed; the third
term is the exact `√φ(q)·√(log X)` loss against Brun–Titchmarsh
(header, item 3). -/
theorem piAP_le_prime_of_sq_le164 {q X a : ℕ} (hq : q.Prime) (hX : 2 ≤ X)
    (ha : a.Coprime q) (hqX : (q : ℝ) ^ 2 ≤ (X : ℝ)) :
    (piAP X q a : ℝ) ≤ Real.sqrt (X : ℝ)
      + 24 * (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
      + 28 * (X : ℝ) / (Real.sqrt (q.totient : ℝ)
          * Real.sqrt (Real.log (X : ℝ))) := by
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := by positivity
  -- numerator bound: `96(X+q²)X log X ≤ 192 X² log X`
  have hnum : 96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)
      ≤ 192 * (X : ℝ) ^ 2 * Real.log (X : ℝ) := by
    have h1 : (X : ℝ) + (q : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by linarith [hqX]
    have hprod := mul_nonneg (sub_nonneg.mpr h1)
      (mul_nonneg hXnn hlogpos.le)
    nlinarith [hprod]
  have hargle : 96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)
        / (q.totient : ℝ)
      ≤ 192 * (X : ℝ) ^ 2 * Real.log (X : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right hnum hφpos.le
  have h192le : Real.sqrt 192 ≤ 14 := by
    have h : Real.sqrt (192 : ℝ) ≤ Real.sqrt (14 ^ 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)] at h
  have hsqrt1 : Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
        * Real.log (X : ℝ) / (q.totient : ℝ))
      ≤ 14 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
          / Real.sqrt (q.totient : ℝ) := by
    have heq : Real.sqrt (192 * (X : ℝ) ^ 2 * Real.log (X : ℝ)
          / (q.totient : ℝ))
        = Real.sqrt 192 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
          / Real.sqrt (q.totient : ℝ) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 192), Real.sqrt_sq hXnn]
    refine (Real.sqrt_le_sqrt hargle).trans (heq.le.trans ?_)
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_pos.mpr hφpos).le
    have hmul := mul_le_mul_of_nonneg_right h192le
      (mul_nonneg hXnn (Real.sqrt_nonneg (Real.log (X : ℝ))))
    -- `√192 * (X * √log) ≤ 14 * (X * √log)`, up to associativity
    have e1 : Real.sqrt 192 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
        = Real.sqrt 192 * ((X : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by ring
    have e2 : 14 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
        = 14 * ((X : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by ring
    rw [e1, e2]
    exact hmul
  have hterm2 : Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
        * Real.log (X : ℝ) / (q.totient : ℝ))
        / ((1 / 2) * Real.log (X : ℝ))
      ≤ 28 * (X : ℝ) / (Real.sqrt (q.totient : ℝ)
          * Real.sqrt (Real.log (X : ℝ))) := by
    have hsqrtL : Real.sqrt (Real.log (X : ℝ))
        * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
      Real.mul_self_sqrt hlogpos.le
    have hLs : Real.sqrt (Real.log (X : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr hlogpos).ne'
    calc Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
            * Real.log (X : ℝ) / (q.totient : ℝ))
            / ((1 / 2) * Real.log (X : ℝ))
        ≤ (14 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
            / Real.sqrt (q.totient : ℝ)) / ((1 / 2) * Real.log (X : ℝ)) :=
          div_le_div_of_nonneg_right hsqrt1 (by positivity)
      _ = 28 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
            / (Real.sqrt (q.totient : ℝ) * Real.log (X : ℝ)) := by
          field_simp [(Real.sqrt_pos.mpr hφpos).ne', hlogpos.ne']
          ring
      _ = 28 * (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
            / ((Real.sqrt (q.totient : ℝ) * Real.sqrt (Real.log (X : ℝ)))
              * Real.sqrt (Real.log (X : ℝ))) := by
          congr 1
          conv_lhs => rw [← hsqrtL]
          ring
      _ = 28 * (X : ℝ) / (Real.sqrt (q.totient : ℝ)
            * Real.sqrt (Real.log (X : ℝ))) :=
          mul_div_mul_right _ _ hLs
  have hterm1 : (12 * (X : ℝ) / (q.totient : ℝ))
        / ((1 / 2) * Real.log (X : ℝ))
      = 24 * (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
    field_simp [hφpos.ne', hlogpos.ne']
    ring
  have h135 := piAP_le_prime hq hX ha
  rw [add_div] at h135
  linarith [h135, hterm2, hterm1.le]

/-- **Tier (C)(ii) — unconditional BT-shaped bound for bounded
`φ(q)`:** for any `K`, `2≤X`, `0<q`, `φ(q) ≤ K` and
`φ(q)·log X ≤ √X`: `π(X; q, a) ≤ (24K+1)·X/(φ(q)·log X)`, for every
`a` (no coprimality needed). From Phase 135's trivial bound; this is
a genuine subrange (`φ(q)` bounded, i.e. `q` in a finite set for fixed
`K`), included to mark exactly where components suffice. -/
theorem piAP_le_uniformBT_of_totient_le164 {K : ℝ} {X q a : ℕ} (hX : 2 ≤ X)
    (hq : 0 < q) (hφK : (q.totient : ℝ) ≤ K)
    (hrange : (q.totient : ℝ) * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ)) :
    (piAP X q a : ℝ) ≤ (24 * K + 1) * (X : ℝ)
      / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have htriv := piAP_le_trivial (X := X) (q := q) (a := a) hX
  have hsqrt_le : Real.sqrt (X : ℝ)
      ≤ (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hφpos hlogpos)]
    calc Real.sqrt (X : ℝ) * ((q.totient : ℝ) * Real.log (X : ℝ))
        ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left hrange (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt hXnn
  have hmain : (12 * (X : ℝ)) / ((1 / 2) * Real.log (X : ℝ))
      ≤ 24 * K * ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))) := by
    have e1 : (12 * (X : ℝ)) / ((1 / 2) * Real.log (X : ℝ))
        = 24 * (q.totient : ℝ)
          * ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))) := by
      field_simp [hφpos.ne', hlogpos.ne']
      ring
    rw [e1]
    have hYnn : (0 : ℝ) ≤ (X : ℝ)
        / ((q.totient : ℝ) * Real.log (X : ℝ)) := by positivity
    have h24 : (24 : ℝ) * (q.totient : ℝ) ≤ 24 * K := by linarith [hφK]
    -- reassociate `24 * φ * Y` to `(24 * φ) * Y`
    have e2 : 24 * (q.totient : ℝ)
          * ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)))
        = (24 * (q.totient : ℝ))
          * ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right h24 hYnn
  refine htriv.trans ?_
  have heq : (24 * K + 1) * (X : ℝ)
        / ((q.totient : ℝ) * Real.log (X : ℝ))
      = 24 * K * ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)))
        + (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)) := by ring
  rw [heq]
  linarith [hsqrt_le, hmain]

/-- **Quantified `X₀(ε)` from Phase 163's unconditional Mertens
rate:** there are constants `C ≥ 1` and `N0` such that for every
`ε > 0` there is `X₀ ≤ N0 + exp((C/ε)³) + exp 1 + 2` with
`|M(x)| ≤ ε·x` for all `x ≥ X₀`. (Phase 149's
`mertensSum_norm_le_epsilon` is the same statement without the
explicit size bound on `X₀`; the rate `|M(N)| ≪ N/(log N)^{1/3}` of
`exists_mertensReal_abs_le_div_log_rpow_v3_corrected163` is what
quantifies `X₀(ε) ≲ exp((C/ε)³)`.) Consequently the choice
`ε = (log X)^{-1/3}` would force `X₀ ≈ X^{C³}` — useless in a BT
assembly — whereas any fixed `ε` gives a fixed constant `X₀(ε)`. -/
theorem exists_mertens_X0_exp_bound163 :
    ∃ C : ℝ, ∃ N0 : ℕ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ X0 : ℕ,
      (X0 : ℝ) ≤ (N0 : ℝ) + Real.exp ((C / ε) ^ 3) + Real.exp 1 + 2 ∧
      ∀ x : ℕ, X0 ≤ x → |mertensReal x| ≤ ε * (x : ℝ) := by
  obtain ⟨_Cd2, _K, C, N0, _hCd1, _hKpos, hrate⟩ :=
    exists_mertensReal_abs_le_div_log_rpow_v3_corrected163
  refine ⟨max C 1, N0, le_max_right _ _, fun ε hε => ?_⟩
  have hC'1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hCle : C ≤ max C 1 := le_max_left _ _
  have hC'pos : (0 : ℝ) < max C 1 := by linarith [hC'1]
  have hCεpos : (0 : ℝ) < max C 1 / ε := div_pos hC'pos hε
  refine ⟨max N0 (max (Nat.ceil (Real.exp ((max C 1 / ε) ^ 3)))
    (Nat.ceil (Real.exp 1))), ?_, fun x hx => ?_⟩
  · -- size bound on `X0`
    have hceil_cube : ((Nat.ceil (Real.exp ((max C 1 / ε) ^ 3)) : ℕ) : ℝ)
        ≤ Real.exp ((max C 1 / ε) ^ 3) + 1 :=
      (Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ Real.exp ((max C 1 / ε) ^ 3) from
          Real.exp_nonneg _)).le
    have hceil1 : ((Nat.ceil (Real.exp 1) : ℕ) : ℝ) ≤ Real.exp 1 + 1 :=
      (Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ Real.exp 1 from Real.exp_nonneg _)).le
    have hN0nn : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg N0
    rw [Nat.cast_max, Nat.cast_max]
    apply max_le
    · have h1 : (0 : ℝ) ≤ Real.exp ((max C 1 / ε) ^ 3) := Real.exp_nonneg _
      have h2 : (0 : ℝ) ≤ Real.exp 1 := Real.exp_nonneg _
      linarith [h1, h2, hN0nn]
    · apply max_le
      · have h2 : (0 : ℝ) ≤ Real.exp 1 := Real.exp_nonneg _
        linarith [hceil_cube, h2, hN0nn]
      · have h1 : (0 : ℝ) ≤ Real.exp ((max C 1 / ε) ^ 3) := Real.exp_nonneg _
        linarith [hceil1, h1, hN0nn]
  · -- the ε-bound for `x ≥ X0`
    have hxN0 : N0 ≤ x := le_trans (le_max_left _ _) hx
    have hxceil_cube : Nat.ceil (Real.exp ((max C 1 / ε) ^ 3)) ≤ x :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hxceil1 : Nat.ceil (Real.exp 1) ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hlogcube : (max C 1 / ε) ^ 3 ≤ Real.log (x : ℝ) := by
      have h1 : Real.exp ((max C 1 / ε) ^ 3) ≤ (x : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hxceil_cube)
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlog1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
      have h1 : Real.exp 1 ≤ (x : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hxceil1)
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hL13 : max C 1 / ε ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 3) := by
      have heq : ((max C 1 / ε) ^ 3) ^ ((1 : ℝ) / 3) = max C 1 / ε := by
        have h13 : ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
        rw [h13]
        exact Real.pow_rpow_inv_natCast hCεpos.le (by norm_num)
      rw [← heq]
      exact Real.rpow_le_rpow (by positivity) hlogcube (by norm_num)
    have hLpos : (0 : ℝ) < Real.log (x : ℝ) ^ ((1 : ℝ) / 3) :=
      lt_of_lt_of_le hCεpos hL13
    have hxnn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
    have hratex := hrate x hxN0
    calc |mertensReal x|
        ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ ((1 : ℝ) / 3) := hratex
      _ ≤ max C 1 * (x : ℝ) / Real.log (x : ℝ) ^ ((1 : ℝ) / 3) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCle hxnn) hLpos.le
      _ ≤ ε * (x : ℝ) := by
          rw [div_le_iff₀ hLpos]
          have hC'le : max C 1
              ≤ ε * Real.log (x : ℝ) ^ ((1 : ℝ) / 3) := by
            have hmul := mul_le_mul_of_nonneg_left hL13 hε.le
            rw [mul_div_cancel₀ _ hε.ne'] at hmul
            exact hmul
          calc max C 1 * (x : ℝ)
              ≤ (ε * Real.log (x : ℝ) ^ ((1 : ℝ) / 3)) * (x : ℝ) :=
                mul_le_mul_of_nonneg_right hC'le hxnn
            _ = ε * (x : ℝ) * Real.log (x : ℝ) ^ ((1 : ℝ) / 3) := by ring

end ProofGen.Erdos479
