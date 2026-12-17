module

public import ProofGen.Erdos479.Phase165PsiMean
public import ProofGen.Erdos479.Phase134AvgChebotarev

/-!
# Erdős Problem 479: Phase 166 — Bombieri–Vinogradov assembly attempt

**Gate outcome (read first).** Tier **(B) conditional + (C) components**:
the Bombieri–Vinogradov estimate is **not** proved unconditionally
here. What is proved unconditionally is the exact averaged
character-sum assembly that the BV proof consumes (weighted primitive
means, three-piece Vaughan split, Cauchy–Schwarz over primitive
characters), together with the unconditional (non-saving) bounds those
components actually have; the saving-strength piece estimates are
isolated in the named hypothesis `UniformVaughanPieceMeanHyp166`, and
under it the averaged BV form `BVChi166` (below) is proved with
explicit constants. The max-over-`a` form
`∑_{q≤Q} max_a |psiAP X q a − X/φ(q)| ≤ C·X/(log X)^A` is **not**
proved (see "Why max_a resists" below), and
`AveragedChebotarevHypFour` is **not** discharged (see "Downstream
check"). Erdős 479 remains open.

## Component inventory (exact names/quantifiers)

*Phase 135* (`Phase135BrunTitchmarsh`): `psiAP X q a` (line 70),
`psiChi X χ` (66), `psiChiOf a X χ` (191), `psiAP_eq_sum_char [NeZero q]
(ha : IsUnit (a : ZMod q)) : (psiAP X q a : ℂ) = (q.totient:ℂ)⁻¹ *
∑_χ conj(χ a)·psiChi X χ` (306); pieces `vaughanTypeI1 u` (215),
`vaughanTypeI2 u v` (219), `vaughanTypeII u v` (223), identity
`psiChi_vaughan` (264); means `sum_prim_psiChi_norm_sq_le (Q X)(hX:1≤X):
∑_{q≤Q}∑^*‖psiChi‖² ≤ 96(X+Q²)X·log X` (154) and
`sum_prim_vaughanTypeI1_le (Q u X)(hX:1≤X): ≤ 8(X+Q²)X(u·log X)²` (799)
— note **no log saving and a factor `u²`**: this is not a
saving-strength Type-I bound. No Type-I₂ or full Type-II mean bound
exists in Phase 135.

*Phase 136* (`Phase136TypeII`): `typeII_dyadic_mean_le_of_sq_le`
(292): dyadic box mean `≤ 24·M·N·(∑|α|²)(∑|β|²)` when `Q²≤N`, by
sup×sieve; `typeII_dyadic_vaughanCore_mean_le` (414): the **ζ-free**
bilinear core `(μ−μ≤u)×(Λ−Λ≤v)` on independent dyadic boxes —
**without** the final `*ζ` convolution and **without** the `mn≤X`
hyperbola cut, so it is not the Vaughan Type-II piece
`vaughanTypeII u v = (μ−μ≤u)(Λ−Λ≤v)*ζ`.

*Phase 148/149* (`Phase148CentralTypeII`, `Phase149Mertens`):
`primKernel_eq_mertens {Q u v}(hcop:∀q≤Q, u,v coprime to q):
primKernel Q u v = ∑_{d≤Q} M_Q(d)φ(d)[u≡v (mod d)]` (148:360);
`typeII_central_bound_of_mertens_input` (148:932) requires
`hScop: ∀m∈S,∀d≤Q, m.Coprime d`, `hTcop` similarly, plus a Mertens
input `∀d≤Q, ‖M_Q(d)‖≤E d`; merged ε-form
`typeII_central_bound_epsilon_merged {ε>0}(Q M N)(α β)(hScop)(hTcop):
∃X0, mean ≤ [ε·Q·(4MN·H_Q+…)+(X0+1)·Q·(4MN+…)]·(∑|α|²)(∑|β|²)`
(149:1050) — even with the ε-Mertens input the coefficient carries a
factor `Q` (Phase 149 header: the sharp `(MN+Q²)` form does not
follow), and the coprime-to-every-`d≤Q` support hypothesis is
**false** on genuine Vaughan dyadic boxes (they contain even `m`
when `Q≥2`).

*Phase 163/164*: `exists_mertens_X0_exp_bound163` (164:472):
`|M(x)|≤εx` for `x≥X0(ε)` with `(X0:ℝ) ≤ N0+exp((C/ε)³)+exp 1+2`.
Consequence used below: a **fixed** ε gives a fixed `X0`; taking
`ε=(log X)^{-1/3}` forces `X0≈X^{C³}`, useless additively. So the
ε-form can only enter at fixed ε, and the log saving in BV must come
from the piece estimates, not from Mertens.

*Phase 165*: single-prime-modulus means (erase-1 form), coprime
filtering at a **single** prime `q`
(`bilinCharSum_filter_coprime_prime165`), and the three-piece
assembly `sum_erase_psiChi_norm_sq_le_three165` at one prime modulus.

## What is proved unconditionally here (Tier C components)

1. `primMeanSq166_le_uncond166` / `primMeanSq166_typeI1_le_uncond166`:
   weighted primitive means (`1/φ(q)` weight, `q≥2`) are at most the
   unweighted Phase 135 means, since `φ(q)≥1`.
2. `primMeanSq166_psi_le_three166`: the averaged three-piece Vaughan
   split of the weighted ψ-mean (Phase 165's assembly, averaged over
   `q≤Q` primitive characters).
3. `primAbsSum166_sq_le166` and
   `primAbsSum166_sq_le_uncond166`: Cauchy–Schwarz in the form
   `(∑_{q≤Q}∑^* ‖psiChi‖/φ(q))² ≤ Q · (weighted ψ-mean)`, and the
   resulting unconditional bound with the exact loss
   `192·Q·X²·log X` in range `Q²≤X` — i.e. a `√(Q·log X)` loss against
   BV, pinpointing precisely where saving must enter.
4. `psiChiOf_eq_sum_filter_coprime166` /
   `bilinCharSum_filter_coprime166`: per-`q` coprime filtering for
   **arbitrary** `q` (Phase 165 was prime-only): in any character sum
   mod `q`, terms with `(n,q)>1` vanish. This reduces Vaughan
   coefficients to `(m,q)=(n,q)=1` **for that fixed `q`**, but does
   **not** give Phase 148/149's hypothesis (coprime to *every* `d≤Q`
   simultaneously) — the filtered sets depend on `q`.
5. `mertensSum_norm_le_epsilon_fixed166`: Phase 149's ε-input with
   Phase 164's explicit `X0(ε)≲exp((C/ε)³)` bound attached.

## Tier B headline (conditional)

Named hypothesis `UniformVaughanPieceMeanHyp166 K A` (BV-strength,
**not proved**): for all `X Q u v` with `2≤X`, `1≤Q`,
`Q ≤ √X/(log X)^{A+1}`, each of the three Vaughan pieces has weighted
primitive mean `≤ K·X²/Q/(log X)^{2A}`. This is exactly the missing
saving-strength Type-I₁/Type-I₂/Type-II input: Phase 135's Type-I₁
bound has `(u·log X)²` in place of `(log X)^{-2A}/Q·X/(X+Q²)`-type
saving; Type-I₂ is absent; full Type-II needs the `*ζ` convolution
and `mn≤X` cut (triple dyadic decomposition) and a sharp
`(MN+Q²)`-form central bound without uniform coprimality — none of
which is in Phases 135/136/148/149. Under this hypothesis,
`bvChi166_of_uniformVaughanPieceMeanHyp166` proves the averaged BV
form `BVChi166 A (3√K)`:
`∑_{2≤q≤Q} ∑^*_χ ‖psiChi X χ‖/φ(q) ≤ 3√K·X/(log X)^A` in the range
`Q ≤ √X/(log X)^{A+1}` (note `A:=1, B:=2` is a valid instance).

## Why the max_a form resists (not proved)

`psiAP_eq_sum_char` expresses `psiAP X q a` via **all** characters
mod `q`. Passing to primitive characters needs conductor grouping
(each `χ mod q` induced from a primitive `χ*` of conductor `d∣q`),
plus the correction `∑_{(n,q)>1}Λ(n) ≪ ω(q)·log X` for replacing
`psiChi` of the induced character by that of `χ*`, none of which is
in the tree. The principal term needs `ψ(X,χ₀)=∑_{(n,q)=1}Λ(n)`
against the main term `X/φ(q)`, i.e. a PNT-strength
`ψ(X)=X+o(X/(log X)^A)`; the tree has only Chebyshev's upper bound
`∑Λ≤12X` (Phase 135). The `Σ_χ` form above (primitive, `1/φ(q)`
weighted, `q≥2`) is the form the Phase 135 assembly actually
consumes (cf. `psiAP_le_prime`'s Cauchy–Schwarz step), with the
`q=1`/principal-character contribution excluded by design.

## Downstream check: AveragedChebotarevHypFour (Phase 134)

**Verdict: BV (even the max_a form, if it were proved) does not imply
`AveragedChebotarevHypFour k`, and the conditional BV proved here
does not either. No implication is claimed.** The remaining steps
are exactly the KMN-averaged Chebotarev content itself:

1. **Different main term / density.** `AveragedChebotarevHypFour`
   (Phase134:67) sums `|#splitPrimesLe (M4 ℓ k) X − X/(ℓ²·log X)|`
   over prime `ℓ≤√X·log X`. By Phase 128
   (`mem_splitPrimesLe_M4_iff`:152, `..._Mk_iff`:174), splitting in
   `M4 ℓ k` (resp. `Mk ℓ k`) is `2ℓ∣p−1 ∧ 4^{(p−1)/(2ℓ)}=1` (resp.
   `k^{(p−1)/(2ℓ)}=1`) in `ZMod p` — the AP condition `p≡1 (mod 2ℓ)`
   cut by a Kummer condition of relative density `≈1/(2ℓ)`. BV for
   Dirichlet characters controls only the cyclotomic/AP condition
   (density `1/φ(2ℓ)≈1/ℓ`); the extra factor `≈ℓ·log X` and the
   Kummer condition are Chebotarev for the fields `M4 ℓ k, Mk ℓ k`
   themselves, averaged over `ℓ`.
2. **Range mismatch.** AveragedChebotarev sums `ℓ` up to
   `√X·log X`; BV holds only for `Q≤√X/(log X)^{A+1}`. The levels
   `(√X/(log X)^{A+1}, √X·log X]` are not covered by BV (Phase 129's
   tail handles `ℓ>√X·log X` for `UBAveragedHypFour`, a different
   statement).
3. **π vs ψ.** AveragedChebotarev counts primes; BV here is a
   `ψ`-character statement. The conversion (Phase 135
   `piAP_le_of_psiAP_le`, a one-sided bound with `√X` loss) loses
   exactly the kind of term the hypothesis cannot afford summed over
   `ℓ`.

So the remaining Hooley step is: averaged Chebotarev for the KMN
fields over prime levels `ℓ` (GRH-strength in the `ℓ`-aspect), which
is `AveragedChebotarevHypFour` itself. Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Weighted primitive mean square (Phase 166):** for a real
coefficient sequence `a`, `∑_{2≤q≤Q} ∑_{χ primitive mod q}
‖psiChiOf a X χ‖²/φ(q)`. The range starts at `q=2` so the principal
character mod `1` (whose `psiChi` is `ψ(X)≈X`) is excluded. -/
noncomputable def primMeanSq166 (Q X : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 2 Q,
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖psiChiOf a X χ‖ ^ 2 / (q.totient : ℝ)

/-- **Averaged primitive character sum (Phase 166):**
`∑_{2≤q≤Q} ∑^*_χ ‖psiChi X χ‖/φ(q)`. This is the Σ_χ form of
Bombieri–Vinogradov consumed by the Phase 135 assembly. -/
noncomputable def primAbsSum166 (Q X : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 2 Q,
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      ‖psiChi X χ‖ / (q.totient : ℝ)

/-- `psiChiOf` at `a = Λ` is `psiChi` (definitional). -/
theorem psiChiOf_vonMangoldt_eq166 {q X : ℕ} (χ : DirichletCharacter ℂ q) :
    psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ = psiChi X χ :=
  rfl

/-- **Per-modulus Cauchy–Schwarz (weighted):** for `0<q`,
`(∑_{χ*} ‖psiChi X χ‖/φ(q))² ≤ ∑_{χ*} ‖psiChi X χ‖²/φ(q)`, by
Cauchy–Schwarz with `(‖psiChi‖/φ, 1)` and `#{χ*} ≤ φ(q)`. -/
theorem sq_sum_filter_norm_div_totient_le166 {q X : ℕ} (hq : 0 < q) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖psiChi X χ‖ / (q.totient : ℝ)) ^ 2
      ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖psiChi X χ‖ ^ 2 / (q.totient : ℝ) := by
  have hqne : NeZero q := ⟨hq.ne_zero⟩
  have hφposℕ : 0 < q.totient := Nat.totient_pos.mpr hq
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hφposℕ
  set T := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    with hTdef
  have hcardT : (T.card : ℝ) ≤ (q.totient : ℝ) := by
    have h1 : T.card ≤ Fintype.card (DirichletCharacter ℂ q) := by
      calc T.card ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = Fintype.card (DirichletCharacter ℂ q) := Finset.card_univ
    have h2 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [Fintype.card_eq_nat_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have h1R : (T.card : ℝ) ≤ (Fintype.card (DirichletCharacter ℂ q) : ℝ) := by
      exact_mod_cast h1
    rwa [h2] at h1R
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T
    (fun χ => ‖psiChi X χ‖ / (q.totient : ℝ)) (fun _ => (1 : ℝ))
  have hSum1 : (∑ _χ ∈ T, (1 : ℝ) ^ 2) = (T.card : ℝ) := by simp
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      (q.totient : ℝ) * (‖psiChi X χ‖ / (q.totient : ℝ)) ^ 2
        = ‖psiChi X χ‖ ^ 2 / (q.totient : ℝ) := by
    intro χ
    rw [div_pow]
    field_simp [hφpos.ne']
  calc (∑ χ ∈ T, ‖psiChi X χ‖ / (q.totient : ℝ)) ^ 2
      = (∑ χ ∈ T, (‖psiChi X χ‖ / (q.totient : ℝ)) * 1) ^ 2 := by simp
    _ ≤ (∑ χ ∈ T, (‖psiChi X χ‖ / (q.totient : ℝ)) ^ 2)
          * (∑ _χ ∈ T, (1 : ℝ) ^ 2) := hcs
    _ = (∑ χ ∈ T, (‖psiChi X χ‖ / (q.totient : ℝ)) ^ 2) * (T.card : ℝ) := by
        rw [hSum1]
    _ ≤ (∑ χ ∈ T, (‖psiChi X χ‖ / (q.totient : ℝ)) ^ 2)
          * (q.totient : ℝ) :=
        mul_le_mul_of_nonneg_left hcardT
          (Finset.sum_nonneg fun χ _ => by positivity)
    _ = ∑ χ ∈ T, ‖psiChi X χ‖ ^ 2 / (q.totient : ℝ) := by
        rw [mul_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => hterm χ

/-- **Cauchy–Schwarz over moduli:** `(primAbsSum166 Q X)² ≤
Q · primMeanSq166 Q X Λ`. Per modulus the previous lemma, then
Cauchy–Schwarz over `q∈Icc 2 Q` (cardinality `≤Q`). -/
theorem primAbsSum166_sq_le166 (Q X : ℕ) :
    (primAbsSum166 Q X) ^ 2
      ≤ (Q : ℝ) * primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n) := by
  have hper : ∀ q ∈ Finset.Icc 2 Q,
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖psiChi X χ‖ / (q.totient : ℝ)) ^ 2
        ≤ ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2
              / (q.totient : ℝ) := by
    intro q hq
    have hq0 : 0 < q := by
      have h := (Finset.mem_Icc.mp hq).1
      omega
    have h := sq_sum_filter_norm_div_totient_le166 (q := q) (X := X) hq0
    refine h.trans_eq ?_
    apply Finset.sum_congr rfl
    intro χ _
    rw [psiChiOf_vonMangoldt_eq166 χ]
  have hcardQ : ((Finset.Icc 2 Q).card : ℝ) ≤ (Q : ℝ) := by
    rw [Nat.card_Icc]
    have hle : Q + 1 - 2 ≤ Q := by omega
    exact_mod_cast hle
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 2 Q)
    (fun q => ∑ χ ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖psiChi X χ‖ / (q.totient : ℝ)) (fun _ => (1 : ℝ))
  have hSum1 : (∑ _q ∈ Finset.Icc 2 Q, (1 : ℝ) ^ 2)
      = ((Finset.Icc 2 Q).card : ℝ) := by simp
  calc (primAbsSum166 Q X) ^ 2
      = (∑ q ∈ Finset.Icc 2 Q,
          (∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖psiChi X χ‖ / (q.totient : ℝ)) * 1) ^ 2 := by simp [primAbsSum166]
    _ ≤ (∑ q ∈ Finset.Icc 2 Q,
            (∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                ‖psiChi X χ‖ / (q.totient : ℝ)) ^ 2)
          * (∑ _q ∈ Finset.Icc 2 Q, (1 : ℝ) ^ 2) := hcs
    _ = (∑ q ∈ Finset.Icc 2 Q,
            (∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                ‖psiChi X χ‖ / (q.totient : ℝ)) ^ 2)
          * ((Finset.Icc 2 Q).card : ℝ) := by rw [hSum1]
    _ ≤ (∑ q ∈ Finset.Icc 2 Q,
            ∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2
                  / (q.totient : ℝ)) * (Q : ℝ) :=
        mul_le_mul (Finset.sum_le_sum hper) hcardQ (by positivity)
          (Finset.sum_nonneg fun q _ => by positivity)
    _ = (Q : ℝ) * primMeanSq166 Q X
          (fun n => ArithmeticFunction.vonMangoldt n) := by
        rw [mul_comm]; rfl

/-- **Weighted ⟹ unweighted (any coefficient sequence):**
`primMeanSq166 Q X a ≤ ∑_{1≤q≤Q}∑^*‖psiChiOf a X χ‖²`, since
`φ(q)≥1` and `Icc 2 Q ⊆ Icc 1 Q`. -/
theorem primMeanSq166_le_unweighted166 (Q X : ℕ) (a : ℕ → ℝ) :
    primMeanSq166 Q X a
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖psiChiOf a X χ‖ ^ 2 else 0 := by
  have hterm : ∀ q ∈ Finset.Icc 2 Q,
      (∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖psiChiOf a X χ‖ ^ 2 / (q.totient : ℝ))
        ≤ ∑ χ : DirichletCharacter ℂ q,
            if χ.IsPrimitive then ‖psiChiOf a X χ‖ ^ 2 else 0 := by
    intro q hq
    have hq0 : 0 < q := by
      have h := (Finset.mem_Icc.mp hq).1
      omega
    have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq0
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro χ _
    split_ifs with _hp
    · exact div_le_self (by positivity) hφ1
    · exact le_refl 0
  calc primMeanSq166 Q X a
      = ∑ q ∈ Finset.Icc 2 Q,
          ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖psiChiOf a X χ‖ ^ 2 / (q.totient : ℝ) := rfl
    _ ≤ ∑ q ∈ Finset.Icc 2 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖psiChiOf a X χ‖ ^ 2 else 0 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖psiChiOf a X χ‖ ^ 2 else 0 := by
        have hsub : Finset.Icc 2 Q ⊆ Finset.Icc 1 Q := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
          exact Finset.mem_Icc.mpr ⟨by omega, hx2⟩
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun q _ _ => Finset.sum_nonneg fun χ _ => by split_ifs <;> positivity)

/-- **Unconditional weighted ψ-mean (non-saving):**
`primMeanSq166 Q X Λ ≤ 96(X+Q²)X·log X` for `X≥1`, from
`primMeanSq166_le_unweighted166` and Phase 135's
`sum_prim_psiChi_norm_sq_le`. This has **no** log saving — the exact
BV gap (summary in header). -/
theorem primMeanSq166_psi_le_uncond166 (Q X : ℕ) (hX : 1 ≤ X) :
    primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ 96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ) := by
  refine (primMeanSq166_le_unweighted166 Q X _).trans ?_
  have heq : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive
          then ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2
          else 0)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖psiChi X χ‖ ^ 2 else 0 := rfl
  rw [heq]
  exact sum_prim_psiChi_norm_sq_le Q X hX

/-- **Unconditional weighted Type-I₁ mean (weak):**
`primMeanSq166 Q X (vaughanTypeI1 u) ≤ 8(X+Q²)X(u·log X)²`, from
Phase 135's `sum_prim_vaughanTypeI1_le`. No saving (see header). -/
theorem primMeanSq166_typeI1_le_uncond166 (Q u X : ℕ) (hX : 1 ≤ X) :
    primMeanSq166 Q X (fun n => vaughanTypeI1 u n)
      ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ)
          * ((u : ℝ) * Real.log (X : ℝ)) ^ 2 := by
  refine (primMeanSq166_le_unweighted166 Q X _).trans ?_
  exact sum_prim_vaughanTypeI1_le Q u X hX

/-- **Unconditional primAbsSum bound with exact loss:**
`(primAbsSum166 Q X)² ≤ Q·96(X+Q²)X·log X`, and in the range
`Q²≤X`, `≤ 192·Q·X²·log X` — a `√(Q·log X)` loss against BV. -/
theorem primAbsSum166_sq_le_uncond166 (Q X : ℕ) (hX : 1 ≤ X) :
    (primAbsSum166 Q X) ^ 2
      ≤ (Q : ℝ) * (96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ)
          * Real.log (X : ℝ)) := by
  refine (primAbsSum166_sq_le166 Q X).trans ?_
  exact mul_le_mul_of_nonneg_left (primMeanSq166_psi_le_uncond166 Q X hX)
    (Nat.cast_nonneg Q)

/-- **Cleaned unconditional bound in range `Q²≤X`:**
`(primAbsSum166 Q X)² ≤ 192·Q·X²·log X` — the `√(Q·log X)` loss
against BV, made explicit. -/
theorem primAbsSum166_sq_le_uncond_clean166 (Q X : ℕ) (hX : 1 ≤ X)
    (hQX : (Q : ℝ) ^ 2 ≤ (X : ℝ)) :
    (primAbsSum166 Q X) ^ 2
      ≤ 192 * (Q : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ) := by
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hLnn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hX)
  have h1 : (X : ℝ) + (Q : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by linarith [hQX]
  refine (primAbsSum166_sq_le_uncond166 Q X hX).trans ?_
  have hstep : 96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)
      ≤ 192 * (X : ℝ) ^ 2 * Real.log (X : ℝ) := by
    have h2 : 96 * ((X : ℝ) + (Q : ℝ) ^ 2) ≤ 96 * (2 * (X : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    calc 96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)
        ≤ (96 * (2 * (X : ℝ))) * (X : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 hXnn) hLnn
      _ = 192 * (X : ℝ) ^ 2 * Real.log (X : ℝ) := by ring
  calc (Q : ℝ) * (96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ)
          * Real.log (X : ℝ))
      ≤ (Q : ℝ) * (192 * (X : ℝ) ^ 2 * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg Q)
    _ = 192 * (Q : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ) := by ring

/-- **Three-piece weighted Vaughan split (averaged):**
`primMeanSq166 Q X Λ ≤ 3·(W_I1 + W_I2 + W_II)` for any `u v`, by
Phase 135's `psiChi_vaughan` pointwise and `(a+b+c)²≤3(a²+b²+c²)`.
This is Phase 165's single-modulus assembly averaged over primitive
characters `q≤Q`. -/
theorem primMeanSq166_psi_le_three166 (Q u v X : ℕ) :
    primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ 3 * (primMeanSq166 Q X (fun n => vaughanTypeI1 u n)
          + primMeanSq166 Q X (fun n => vaughanTypeI2 u v n)
          + primMeanSq166 Q X (fun n => vaughanTypeII u v n)) := by
  have hpoint : ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q,
      ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2
          / (q.totient : ℝ)
        ≤ 3 * (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2
              / (q.totient : ℝ)
            + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖ ^ 2
                / (q.totient : ℝ)
            + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2
                / (q.totient : ℝ)) := by
    intro q hq χ
    have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq
    have hnorm : ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2
        ≤ 3 * (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2
            + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖ ^ 2
            + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2) := by
      have htri : ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ
            + psiChiOf (fun n => vaughanTypeI2 u v n) X χ
            + psiChiOf (fun n => vaughanTypeII u v n) X χ‖
          ≤ ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖
            + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖
            + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hdecomp : psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ
          = psiChiOf (fun n => vaughanTypeI1 u n) X χ
            + psiChiOf (fun n => vaughanTypeI2 u v n) X χ
            + psiChiOf (fun n => vaughanTypeII u v n) X χ := by
        rw [psiChiOf_vonMangoldt_eq166 χ]
        exact psiChi_vaughan u v X χ
      rw [hdecomp]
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
    calc ‖psiChiOf (fun n => ArithmeticFunction.vonMangoldt n) X χ‖ ^ 2
            / (q.totient : ℝ)
        ≤ (3 * (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2
              + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖ ^ 2
              + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2))
            / (q.totient : ℝ) :=
          by exact div_le_div_of_nonneg_right hnorm hφpos.le
      _ = 3 * (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2
              / (q.totient : ℝ)
            + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖ ^ 2
                / (q.totient : ℝ)
            + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2
                / (q.totient : ℝ)) := by ring
  calc primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ ∑ q ∈ Finset.Icc 2 Q,
          ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            3 * (‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2
                / (q.totient : ℝ)
              + ‖psiChiOf (fun n => vaughanTypeI2 u v n) X χ‖ ^ 2
                  / (q.totient : ℝ)
              + ‖psiChiOf (fun n => vaughanTypeII u v n) X χ‖ ^ 2
                  / (q.totient : ℝ)) :=
        Finset.sum_le_sum fun q hq =>
          Finset.sum_le_sum fun χ _ =>
            hpoint q (by have h := (Finset.mem_Icc.mp hq).1; omega) χ
    _ = 3 * (primMeanSq166 Q X (fun n => vaughanTypeI1 u n)
          + primMeanSq166 Q X (fun n => vaughanTypeI2 u v n)
          + primMeanSq166 Q X (fun n => vaughanTypeII u v n)) := by
        simp only [primMeanSq166, ← Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **Coprime filtering at arbitrary modulus (single sum):** terms
with `(n,q)>1` vanish in `psiChiOf a X χ`, so the sum may be taken
over `(n,q)=1`. Per fixed `q` only — not coprime to every `d≤Q`
(see header). -/
theorem psiChiOf_eq_sum_filter_coprime166 {q : ℕ} (a : ℕ → ℝ) (X : ℕ)
    (χ : DirichletCharacter ℂ q) :
    psiChiOf a X χ
      = ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n.Coprime q),
          ((a n : ℝ) : ℂ) * χ (n : ZMod q) := by
  unfold psiChiOf
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro n hnI hnF
  have hncp : ¬ n.Coprime q := fun hc =>
    hnF (Finset.mem_filter.mpr ⟨hnI, hc⟩)
  have hz : χ (n : ZMod q) = 0 :=
    (MulChar.apply_eq_zero_iff).mpr
      (fun hunit => hncp ((ZMod.isUnit_iff_coprime n q).mp hunit))
  rw [hz]; simp

/-- **Coprime filtering at arbitrary modulus (bilinear form):**
Phase 165's `bilinCharSum_filter_coprime_prime165` at general `q`
(no primality used). The filtered boxes depend on `q`, so this does
not supply Phase 148/149's uniform-in-`d≤Q` coprime support. -/
theorem bilinCharSum_filter_coprime166 {q : ℕ}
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

/-- **Fixed-ε Mertens input with quantified `X0` (Phase 166 form of
Phase 149's `mertensSum_norm_le_epsilon` via Phase 164's rate):**
there are `C≥1`, `N0` (from `exists_mertens_X0_exp_bound163`) such
that for every fixed `ε>0` there is `X0 ≤ N0+exp((C/ε)³)+exp 1+2`
with `‖M_Q(d)‖ ≤ ε·(Q/d)` whenever `X0 ≤ Q/d`. Fixed ε is essential:
`ε=(log X)^{-1/3}` forces `X0≈X^{C³}` (Phase 164 header). -/
theorem mertensSum_norm_le_epsilon_fixed166 {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (N0 X0 : ℕ), 1 ≤ C
      ∧ (X0 : ℝ) ≤ (N0 : ℝ) + Real.exp ((C / ε) ^ 3) + Real.exp 1 + 2
      ∧ ∀ Q d : ℕ, X0 ≤ Q / d →
          ‖((mertensSum Q d : ℤ) : ℂ)‖ ≤ ε * ((Q : ℝ) / (d : ℝ)) := by
  obtain ⟨C, N0, hC, hX0⟩ := exists_mertens_X0_exp_bound163
  obtain ⟨X0, hbound, hle⟩ := hX0 ε hε
  refine ⟨C, N0, X0, hC, hbound, fun Q d hd => ?_⟩
  rw [norm_mertensSum_eq_abs_mertensReal]
  refine (hle (Q / d) hd).trans ?_
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le hε.le

/-- **The named missing input (Tier B hypothesis, BV-strength, not
proved):** saving-strength weighted primitive means for all three
Vaughan pieces, uniformly in the truncation parameters `u v`, in the
range `Q ≤ √X/(log X)^{A+1}`. Phase 135 supplies only the weak
Type-I₁ bound `8(X+Q²)X(u·log X)²` (no saving); Type-I₂ is absent;
the full Type-II piece (with `*ζ` convolution and `mn≤X` cut) and a
sharp `(MN+Q²)` central bound without uniform coprimality are absent
from Phases 136/148/149 (see header). -/
def UniformVaughanPieceMeanHyp166 (K : ℝ) (A : ℕ) : Prop :=
  ∀ X Q u v : ℕ, 1 ≤ Q → 2 ≤ X →
    (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
    primMeanSq166 Q X (fun n => vaughanTypeI1 u n)
        ≤ K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A)
      ∧ primMeanSq166 Q X (fun n => vaughanTypeI2 u v n)
          ≤ K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A)
      ∧ primMeanSq166 Q X (fun n => vaughanTypeII u v n)
          ≤ K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A)

/-- **Averaged BV in Σ_χ form (Phase 166):** exponent `A` of log
saving, range exponent `A+1`, constant `C`. -/
def BVChi166 (A : ℕ) (C : ℝ) : Prop :=
  ∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
    (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
    primAbsSum166 Q X ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A

/-- **Tier B headline:** under
`UniformVaughanPieceMeanHyp166 K A` (`K≥0`), the averaged BV form
`BVChi166 A (3√K)` holds: three-piece split
(`primMeanSq166_psi_le_three166`), the piece hypothesis at
`u=v=1`, and `primAbsSum166_sq_le166` give
`(primAbsSum166)² ≤ Q·9K·X²/Q/(log X)^{2A} = 9K·X²/(log X)^{2A}`.
The hypothesis is named and unproved (see header). -/
theorem bvChi166_of_uniformVaughanPieceMeanHyp166 {K : ℝ} (hK : 0 ≤ K)
    {A : ℕ} (h : UniformVaughanPieceMeanHyp166 K A) :
    BVChi166 A (3 * Real.sqrt K) := by
  intro X Q hQ hX hrange
  obtain ⟨hI1, hI2, hII⟩ := h X Q 1 1 hQ hX hrange
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hWψ : primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ 9 * K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A) := by
    refine (primMeanSq166_psi_le_three166 Q 1 1 X).trans ?_
    have hsum : primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
          + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
          + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
        ≤ 3 * (K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A)) := by
      have h1 : primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
            + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
            + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
          ≤ (K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A))
            + (K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A))
            + (K * (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A)) :=
        add_le_add (add_le_add hI1 hI2) hII
      refine h1.trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
    ring
  have hS2 : (primAbsSum166 Q X) ^ 2
      ≤ 9 * K * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (2 * A) := by
    refine (primAbsSum166_sq_le166 Q X).trans ?_
    refine (mul_le_mul_of_nonneg_left hWψ hQpos.le).trans_eq ?_
    field_simp [hQpos.ne']
  have hSnn : 0 ≤ primAbsSum166 Q X := by
    unfold primAbsSum166
    exact Finset.sum_nonneg fun q _ =>
      Finset.sum_nonneg fun χ _ =>
        div_nonneg (norm_nonneg _) (Nat.cast_nonneg q.totient)
  have hRnn : (0 : ℝ) ≤ 3 * Real.sqrt K * (X : ℝ)
      / (Real.log (X : ℝ)) ^ A :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg K)) hXnn)
      (pow_nonneg hlogpos.le A)
  have hsq_eq : (3 * Real.sqrt K * (X : ℝ)
        / (Real.log (X : ℝ)) ^ A) ^ 2
      = 9 * K * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (2 * A) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hK, ← pow_mul]
    have hA2 : A * 2 = 2 * A := by ring
    rw [hA2]
    ring
  have hle := Real.sqrt_le_sqrt hS2
  rw [Real.sqrt_sq hSnn, ← hsq_eq, Real.sqrt_sq hRnn] at hle
  exact hle

/-- **Tier B existential form:** from `∃ K A, 0≤K ∧
UniformVaughanPieceMeanHyp166 K A`, there exist `A B` (with
`B=A+1`) and `C=3√K` such that `primAbsSum166 Q X ≤ C·X/(log X)^A`
for `1≤Q`, `2≤X`, `Q≤√X/(log X)^B`. The hypothesis input remains
open; no unconditional BV is claimed. -/
theorem exists_bvChi166_of_uniformVaughanPieceMeanHyp166
    (h : ∃ (K : ℝ) (A : ℕ), 0 ≤ K ∧ UniformVaughanPieceMeanHyp166 K A) :
    ∃ (A B : ℕ) (C : ℝ), B = A + 1 ∧
      ∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
        (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B →
        primAbsSum166 Q X ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨K, A, hK, hhyp⟩ := h
  exact ⟨A, A + 1, 3 * Real.sqrt K, rfl,
    bvChi166_of_uniformVaughanPieceMeanHyp166 hK hhyp⟩

end ProofGen.Erdos479
