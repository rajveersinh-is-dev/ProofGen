module

public import ProofGen.Erdos479.Phase138SignedMoment
public import ProofGen.Erdos479.Phase131Parseval
public import Mathlib.Data.Nat.Totient

/-!
# Erdős Problem 479: Phase 167 — SecondMomentHypFour Attack (Parseval Route)

Target (Phase 138, `Phase138SignedMoment.lean:134-137`) — quoted exactly:

```
def SecondMomentHypFour (k : ℤ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X ≤
      (mainFour k X / 2) ^ 2
```

where (Phase 138 `:120-128`)
`charSecondMomentTermFour k p = (∑_{χ≠1} ‖charSumFour k p χ‖²)/φ(ordFour p)²`,
`weightedCharSecondMomentFour k X = ∑_{p≤X adm} (φ_p − 1)·charSecondMomentTermFour k p`,
and `charSumFour k p χ = ∑_{q ∈ bigPrimeDivsFour k p} χ(q)` (Phase 15:
`bigPrimeDivsFour k p` = prime divisors `q > p`, `q ∤ ordFour p`, of `4^p − k`).

## Scale sanity (computed before assembling — the headline finding)

By erased Parseval (Phase 138 `charSecondMomentTermFour_eq`, from Phase 26
`parseval_sum_norm_sq_four`), per admissible prime, with
`m_p = mainTermFour k p = ω_p/φ_p`, `P_p = pairsCardFour k p`:

`charSecondMomentTerm p = P_p/φ_p − m_p² = (m_p − m_p²) + (P_p − ω_p)/φ_p`.

The second summand is the off-diagonal collision term (`≥ 0`); the first is
the diagonal-minus-principal term.  Hence (proved below,
`weightedCharSecondMomentFour_eq_diagAdj_add_offDiagWeighted167`)

`W_X = Σ_p (φ_p−1)(m_p − m_p²)  +  Σ_p (φ_p−1)(P_p−ω_p)/φ_p`,

with the off-diagonal weighted sum `≥ 0`: **no cancellation between diagonal
and off-diagonal is available in the weighted moment.**  The pure diagonal
part is `Σ_p (φ_p−1)m_p = Σ_p ω_p − mainFour` (proved componentwise below).

In the "good" regime `φ_p ≥ 2` and `m_p ≤ 1/2` for every admissible `p ≤ X`,
the diagonal alone gives (proved below)

`W_X ≥ mainFour/2`,   while the hypothesis needs
`W_X ≤ mainFour²/(4N_X) ≤ mainFour/8`   (using `mainFour ≤ N_X/2`),

i.e. **the required bound is a factor `4` below the diagonal size** in the
good regime — the hypothesis is below natural diagonal scale, not merely
unproved.  Formally: `not_card_mul_weighted_le_of_forall_good167` shows the
defining inequality fails at every `X` with `mainFour k X > 0` under the
∀-good hypotheses, and
`not_secondMomentHypFour_of_eventually_forall_good167` shows
`SecondMomentHypFour k` is false if the ∀-good regime holds eventually.
This matches Phase 138's honest labelling (`Phase138SignedMoment.lean:77-105`:
natural scale `PairsSum ≥ main`, required `≤ main²/(4N)`), and sharpens it
from the PairsSum proxy to the weighted moment itself.

## What is proved here (Tier C)

1. **Phase 131a class-form Parseval per prime**
   (`pairsCardFour_eq_sum_classCount_sq167`, via Phase 131
   `parseval_general` at `S = bigPrimeDivsFour k p`, `a ≡ 1`):
   `P_p = ∑_{r unit mod ord_p(4)} n_{p,r}²`, `n_{p,r} = #{q ∈ big : q ≡ r}`,
   and the diagonal/off-diagonal split `P_p = ω_p + ∑_r (n_{p,r}² − n_{p,r})`
   (`pairsCardFour_eq_omega_add_offClass167`), off-class sum `≥ 0`.
2. **Exact diagonal/off-diagonal expansion of the weighted moment**
   (above), with `offDiagWeighted ≥ 0`, and the pure-diagonal lower bound
   `W_X ≥ (Σ_{p∈G} m_p)/2` over any good subset `G`
   (`sum_mainTerm_half_le_weighted167`).
3. **Conditional scale obstruction** (∀-good form above), plus
   `two_le_totient_ordFour_of_gt167`: `φ_p ≥ 2` for every admissible `p > 5`
   unconditionally (`φ_p = 1` forces `ord_p(4) ∈ {1,2}`, i.e. `p ∣ 15`).
   So in the ∀-good hypotheses only the small-main-term condition
   `ω_p ≤ φ_p/2` is genuinely analytic.
4. **Unweighted natural-scale identity**
   (`unweightedCharSecondMomentFour_eq167`):
   `Σ_p charSecondMomentTerm p = mainFour − Σ_p m_p² + OffDiagFour`
   (Phase 26 `OffDiagFour`), hence `≤ mainFour + OffDiagFour`.  This is the
   natural-scale (LSQ) second moment; the `(φ_p − 1)` weight in
   `SecondMomentHypFour` is exactly what destroys this scale, since the
   weighted off-diagonal `(φ_p−1)(P_p−ω_p)/φ_p` is `≈ φ_p` times the LSQ
   off-diagonal term `(P_p−ω_p)/φ_p`.
5. **Corrected natural-scale bound (proved, Tier C substitute):**
   `W_X ≤ PairsSumFour − mainFour` (`weightedCharSecondMomentFour_le167`),
   packaged as `CorrectedSecondMomentBoundFour` (proved with `C = 1`).
   This is a true bound at natural scale; it does **not** imply
   `SignedEquidHypFour` (Phase 138 barrier (C): the `N_X` Cauchy–Schwarz
   factor and the `(φ_p−1)` price are the obstruction), so it is not a
   terminal substitute hypothesis.

## Pinpointed remaining estimate (what resists)

Removing the ∀-good hypothesis requires controlling the bad set
`B_X = {p ≤ X adm : φ_p < 2 or ω_p > φ_p/2}`: by (3) the `φ_p < 2` part is
finite (`p ≤ 5`), so the resisting sum is the bad main-mass
`Σ_{p∈B_X} ω_p/φ_p` together with the principal subtraction
`Σ_p (φ_p−1)m_p²` on bad primes (the only diagonal component that can be
negative, when `m_p > 1`).  Phase 129 (`card_filter_orderOf_eq_four_le`:
`#{p : ord_p(4) = d} ≤ 3φ(d)`) bounds the *count* of small-order primes per
exact order, but not their `ω_p`-mass; no result in the tree bounds
`Σ_{p∈B_X} m_p` by `o(mainFour)`.  Equivalently, via Phase 131's primitive
(Möbius) orthogonality `sum_primitive_char_mul_conj_eq` regrouped by
conductor `d ∣ ord_p(4)`, the resisting coefficient is
`Σ_{p : d ∣ ord_p(4), discLogFour p ≡ A (mod d), q ∣ 4^p − k} φ(ord_p(4))⁻¹`,
which depends on `(d, A, q)` — Phase 138 route-(A) blockage
(`Phase138SignedMoment.lean:24-51`, per-group sieve
`group_coeff_largeSieve_le:547` pays the `8(N+Q²)` factor per group).

The Λ/large-sieve route does not apply to this defect: Phase 135
`sum_prim_psiChi_norm_sq_le` controls
`∑_{q≤Q}∑^*_χ |∑_{n≤X} Λ(n)χ(n)|²` (coefficients `Λ(n)`, one `n`-sum), and
Phase 133 `largeSieve_prim_sharp` needs one coefficient sequence `a_n`.
Here the coefficient support `bigPrimeDivsFour k p` and the modulus
`ordFour p` both vary with the outer prime `p`; there is no `Λ(n)` (and no
Mertens kernel — the Möbius weights of Phase 131's primitive orthogonality
enter only after the blocked conductor regrouping above, and Phase 163's
unconditional Mertens rate has no kernel to act on in the per-prime form).

**Outcome: Tier C.  `SecondMomentHypFour` is not discharged; in the good
regime it is proved to fail (bound below diagonal size).  Parseval
expansion, diagonal lower bound, natural-scale identity and the corrected
bound are proved.  `SignedEquidHypFour` is not discharged (Tier B not
achieved); the Phase 141 terminal corollaries therefore retain
`SecondMomentHypFour` as a (now scale-refuted in the good regime) named
hypothesis.**
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Sum of reduced prime-divisor counts `Σ_p ω_p` over admissible `p ≤ X`
(Phase 167). -/
noncomputable def omegaSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (omegaFour k p : ℝ)

/-- Off-diagonal collision count `Σ_p (pairs_p − ω_p)` (Phase 167). -/
noncomputable def offDiagCountFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, ((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ))

/-- Diagonal-minus-principal per-prime term `(φ_p − 1)(m_p − m_p²)`
(Phase 167). -/
noncomputable def diagAdjTermFour (k : ℤ) (p : ℕ) : ℝ :=
  ((Nat.totient (ordFour p) : ℝ) - 1) *
    (mainTermFour k p - (mainTermFour k p) ^ 2)

/-- Summed diagonal-minus-principal term (Phase 167). -/
noncomputable def diagAdjFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, diagAdjTermFour k p

/-- Weighted off-diagonal per-prime term `(φ_p − 1)(pairs_p − ω_p)/φ_p`
(Phase 167). -/
noncomputable def offDiagWeightedTermFour (k : ℤ) (p : ℕ) : ℝ :=
  ((Nat.totient (ordFour p) : ℝ) - 1) *
    (((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ)) /
      (Nat.totient (ordFour p) : ℝ))

/-- Summed weighted off-diagonal term (Phase 167). -/
noncomputable def offDiagWeightedFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, offDiagWeightedTermFour k p

/-- Unweighted second moment `Σ_p charSecondMomentTermFour k p`
(Phase 167; the natural LSQ-scale object). -/
noncomputable def unweightedCharSecondMomentFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, charSecondMomentTermFour k p

/-- **Corrected natural-scale second-moment bound** (Phase 167): the
weighted moment is `O(PairsSumFour)` at natural scale.  Proved below with
`C = 1` (in fact `≤ PairsSumFour − mainFour`); this does not imply
`SignedEquidHypFour` (Phase 138 barrier (C)). -/
def CorrectedSecondMomentBoundFour (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
    weightedCharSecondMomentFour k X ≤ C * PairsSumFour k X

/-- Class count `n_{p,r} = #{q ∈ bigPrimeDivsFour k p : q ≡ r (mod ord_p 4)}`
(Phase 167). -/
noncomputable def classCountFour (k : ℤ) (p : ℕ) (r : ZMod (ordFour p)) : ℕ :=
  ((bigPrimeDivsFour k p).filter
    (fun q : ℕ => ((q : ZMod (ordFour p)) = r))).card

/-- Off-class collision sum `Σ_{r unit} (n_{p,r}² − n_{p,r})` (Phase 167). -/
noncomputable def offClassFour (k : ℤ) (p : ℕ) [NeZero (ordFour p)] : ℝ :=
  ∑ r : ZMod (ordFour p), if IsUnit r then
    (classCountFour k p r : ℝ) ^ 2 - (classCountFour k p r : ℝ) else 0

/-- Per-prime diagonal/off-diagonal split of the weighted second moment:
`(φ−1)·SM_p = (φ−1)(m_p − m_p²) + (φ−1)(pairs_p − ω_p)/φ_p`, from erased
Parseval (`charSecondMomentTermFour_eq`). -/
theorem weightedTermFour167_eq_diagAdj_add_offDiagWeighted {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    ((Nat.totient (ordFour p) : ℝ) - 1) * charSecondMomentTermFour k p =
      diagAdjTermFour k p + offDiagWeightedTermFour k p := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφne : (Nat.totient (ordFour p) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
  rw [charSecondMomentTermFour_eq hp]
  unfold diagAdjTermFour offDiagWeightedTermFour mainTermFour
  field_simp
  ring

/-- The weighted off-diagonal per-prime term is nonnegative
(`pairs_p ≥ ω_p`, Phase 138 diagonal). -/
theorem offDiagWeightedTermFour_nonneg167 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    0 ≤ offDiagWeightedTermFour k p := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφ1 : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  unfold offDiagWeightedTermFour
  apply mul_nonneg (by linarith)
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr (omegaFour_le_pairsCardFour k p)

/-- Summed weighted off-diagonal term is nonnegative. -/
theorem offDiagWeightedFour_nonneg167 (k : ℤ) (X : ℕ) :
    0 ≤ offDiagWeightedFour k X := by
  unfold offDiagWeightedFour
  exact Finset.sum_nonneg (fun p hp =>
    offDiagWeightedTermFour_nonneg167 (mem_admLeFour_iff.mp hp).2)

/-- Summed exact expansion: weighted moment = diagonal-minus-principal
sum + weighted off-diagonal sum. -/
theorem weightedCharSecondMomentFour_eq_diagAdj_add_offDiagWeighted167
    (k : ℤ) (X : ℕ) :
    weightedCharSecondMomentFour k X =
      diagAdjFour k X + offDiagWeightedFour k X := by
  unfold weightedCharSecondMomentFour diagAdjFour offDiagWeightedFour
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p hp =>
    weightedTermFour167_eq_diagAdj_add_offDiagWeighted
      (mem_admLeFour_iff.mp hp).2)

/-- Per-prime pure-diagonal bound: `(φ−1)(m − m²) ≤ ω − m`
(the subtracted `(φ−1)m²` is nonnegative; `(φ−1)m = ω − m`). -/
theorem diagAdjTermFour_le167 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    diagAdjTermFour k p ≤ (omegaFour k p : ℝ) - mainTermFour k p := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφne : (Nat.totient (ordFour p) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
  have hφ1 : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  have hle1 : diagAdjTermFour k p ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) * mainTermFour k p := by
    unfold diagAdjTermFour
    have hsq : (0 : ℝ) ≤ (mainTermFour k p) ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left
      (show mainTermFour k p - (mainTermFour k p) ^ 2 ≤ mainTermFour k p by
        linarith) (show (0 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) - 1 by linarith)
    exact h
  have hle2 : ((Nat.totient (ordFour p) : ℝ) - 1) * mainTermFour k p =
      (omegaFour k p : ℝ) - mainTermFour k p := by
    unfold mainTermFour
    field_simp
  exact hle2 ▸ hle1

/-- Summed pure-diagonal bound: diagonal-minus-principal sum
`≤ Σ_p ω_p − mainFour`. -/
theorem diagAdjFour_le167 (k : ℤ) (X : ℕ) :
    diagAdjFour k X ≤ omegaSumFour k X - mainFour k X := by
  unfold diagAdjFour omegaSumFour mainFour
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun p hp =>
    diagAdjTermFour_le167 (mem_admLeFour_iff.mp hp).2)

/-- Per-prime weighted off-diagonal bound:
`(φ−1)(pairs−ω)/φ ≤ pairs − ω` (factor `(φ−1)/φ ≤ 1`). -/
theorem offDiagWeightedTermFour_le167 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    offDiagWeightedTermFour k p ≤
      (pairsCardFour k p : ℝ) - (omegaFour k p : ℝ) := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  have hφne : (Nat.totient (ordFour p) : ℝ) ≠ 0 := hφposR.ne'
  have hnn : (0 : ℝ) ≤ (pairsCardFour k p : ℝ) - (omegaFour k p : ℝ) :=
    sub_nonneg.mpr (omegaFour_le_pairsCardFour k p)
  unfold offDiagWeightedTermFour
  calc ((Nat.totient (ordFour p) : ℝ) - 1) *
        (((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ)) /
          (Nat.totient (ordFour p) : ℝ))
      = (((Nat.totient (ordFour p) : ℝ) - 1) /
          (Nat.totient (ordFour p) : ℝ)) *
        ((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ)) := by
        field_simp
    _ ≤ 1 * ((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by
          rw [div_le_one hφposR]; linarith) hnn
    _ = (pairsCardFour k p : ℝ) - (omegaFour k p : ℝ) := one_mul _

/-- Summed version: weighted off-diagonal sum `≤` off-diagonal count. -/
theorem offDiagWeightedFour_le167 (k : ℤ) (X : ℕ) :
    offDiagWeightedFour k X ≤ offDiagCountFour k X := by
  unfold offDiagWeightedFour offDiagCountFour
  exact Finset.sum_le_sum (fun p hp =>
    offDiagWeightedTermFour_le167 (mem_admLeFour_iff.mp hp).2)

/-- Collision split: `PairsSumFour = Σ_p ω_p + Σ_p (pairs_p − ω_p)`. -/
theorem pairsSumFour_eq_omegaSum_add_offDiagCount167 (k : ℤ) (X : ℕ) :
    PairsSumFour k X = omegaSumFour k X + offDiagCountFour k X := by
  unfold PairsSumFour omegaSumFour offDiagCountFour
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => by ring)

/-- **Corrected natural-scale bound (proved):**
`W_X ≤ PairsSumFour − mainFour ≤ PairsSumFour`.  Sharper than Phase 138
`weightedCharSecondMomentFour_le_pairsSumFour` by the main term. -/
theorem weightedCharSecondMomentFour_le167 (k : ℤ) (X : ℕ) :
    weightedCharSecondMomentFour k X ≤ PairsSumFour k X - mainFour k X := by
  have h1 := weightedCharSecondMomentFour_eq_diagAdj_add_offDiagWeighted167 k X
  have h2 := diagAdjFour_le167 k X
  have h3 := offDiagWeightedFour_le167 k X
  have h4 := pairsSumFour_eq_omegaSum_add_offDiagCount167 k X
  linarith

/-- The corrected natural-scale bound holds with `C = 1`. -/
theorem correctedSecondMomentBoundFour_proved167 (k : ℤ) :
    CorrectedSecondMomentBoundFour k := by
  refine ⟨1, by norm_num, fun X => ?_⟩
  rw [one_mul]
  have h := weightedCharSecondMomentFour_le167 k X
  have hm := mainFour_nonneg138 k X
  linarith

/-- Off-diagonal (Phase 26) sum is nonnegative (per-prime `pairs ≥ ω`). -/
theorem offDiagFour_nonneg167 (k : ℤ) (X : ℕ) : 0 ≤ OffDiagFour k X := by
  unfold OffDiagFour
  refine Finset.sum_nonneg (fun p hp => ?_)
  have hadm : p ∈ admissibleFourPrimes k := (mem_admLeFour_iff.mp hp).2
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hadm
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  exact div_nonneg (sub_nonneg.mpr (omegaFour_le_pairsCardFour k p)) hφposR.le

/-- **Unweighted natural-scale identity (Parseval expansion):**
`Σ_p SM_p = mainFour − Σ_p m_p² + OffDiagFour`
(Phase 26 off-diagonal).  Diagonal `q = q'` gives `mainFour`, principal
subtraction gives `−Σ m_p²`, off-diagonal collisions give `OffDiagFour`. -/
theorem unweightedCharSecondMomentFour_eq167 (k : ℤ) (X : ℕ) :
    unweightedCharSecondMomentFour k X =
      mainFour k X -
        (∑ p ∈ admLeFour k X, (mainTermFour k p) ^ 2) + OffDiagFour k X := by
  have hterm : ∀ p ∈ admLeFour k X,
      charSecondMomentTermFour k p =
        mainTermFour k p - (mainTermFour k p) ^ 2 +
          ((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ)) /
            (Nat.totient (ordFour p) : ℝ) := by
    intro p hp
    have hadm : p ∈ admissibleFourPrimes k := (mem_admLeFour_iff.mp hp).2
    rw [charSecondMomentTermFour_eq hadm]
    unfold mainTermFour
    ring
  unfold unweightedCharSecondMomentFour mainFour OffDiagFour
  calc (∑ p ∈ admLeFour k X, charSecondMomentTermFour k p)
      = ∑ p ∈ admLeFour k X,
          (mainTermFour k p - (mainTermFour k p) ^ 2 +
            ((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ)) /
              (Nat.totient (ordFour p) : ℝ)) :=
        Finset.sum_congr rfl hterm
    _ = mainFour k X -
          (∑ p ∈ admLeFour k X, (mainTermFour k p) ^ 2) + OffDiagFour k X := by
        unfold mainFour OffDiagFour
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Natural-scale bound: unweighted moment `≤ mainFour + OffDiagFour`
(the LSQ-scale estimate; contrast the `(φ_p−1)`-weighted moment). -/
theorem unweightedCharSecondMomentFour_le167 (k : ℤ) (X : ℕ) :
    unweightedCharSecondMomentFour k X ≤ mainFour k X + OffDiagFour k X := by
  rw [unweightedCharSecondMomentFour_eq167]
  have hsq : (0 : ℝ) ≤ ∑ p ∈ admLeFour k X, (mainTermFour k p) ^ 2 :=
    Finset.sum_nonneg (fun p _ => by positivity)
  linarith

/-- Real Parseval (full character sum), extracted from Phase 26's complex
form. -/
theorem parseval_real167 {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    (∑ χ : DirichletCharacter ℂ (ordFour p), ‖charSumFour k p χ‖ ^ 2) =
      (Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ) := by
  have h := parseval_sum_norm_sq_four hp
  have hcast : (((∑ χ : DirichletCharacter ℂ (ordFour p),
        ‖charSumFour k p χ‖ ^ 2) : ℝ) : ℂ) =
      (((Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ)) : ℂ) := by
    unfold pairsCardFour
    push_cast at h
    push_cast
    exact h
  exact_mod_cast hcast

/-- **Phase 131a class-form Parseval per prime:** collisions
`pairs_p = ∑_{r : ZMod (ord_p 4)} [r unit] · n_{p,r}²`
(`parseval_general`, Phase 131, at `S = bigPrimeDivsFour k p`, `a ≡ 1`;
the unit-class form of Phase 131a). -/
theorem pairsCardFour_eq_sum_classCount_sq167 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) [NeZero (ordFour p)] :
    (pairsCardFour k p : ℝ) =
      ∑ r : ZMod (ordFour p), if IsUnit r then
        (classCountFour k p r : ℝ) ^ 2 else 0 := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφne : (Nat.totient (ordFour p) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
  have hgen := parseval_general (q := ordFour p) (bigPrimeDivsFour k p)
    (fun _ => (1 : ℂ))
  have hLHS : (∑ χ : DirichletCharacter ℂ (ordFour p),
        ‖∑ n ∈ bigPrimeDivsFour k p, (1 : ℂ) * χ (n : ZMod (ordFour p))‖ ^ 2) =
      ∑ χ : DirichletCharacter ℂ (ordFour p), ‖charSumFour k p χ‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro χ _
    have hsum : (∑ n ∈ bigPrimeDivsFour k p,
        (1 : ℂ) * χ (n : ZMod (ordFour p))) = charSumFour k p χ := by
      unfold charSumFour
      exact Finset.sum_congr rfl (fun q _ => one_mul _)
    rw [hsum]
  rw [hLHS, parseval_real167 hp] at hgen
  have hterm : ∀ r : ZMod (ordFour p),
      (if IsUnit r then
        ‖∑ n ∈ (bigPrimeDivsFour k p).filter
          (fun n : ℕ => (n : ZMod (ordFour p)) = r), (1 : ℂ)‖ ^ 2 else 0) =
      (if IsUnit r then (classCountFour k p r : ℝ) ^ 2 else 0) := by
    intro r
    by_cases hr : IsUnit r
    · rw [ite_eq_left hr, ite_eq_left hr]
      simp [classCountFour]
    · rw [ite_eq_right hr, ite_eq_right hr]
  have hsum : (∑ r : ZMod (ordFour p), if IsUnit r then
        ‖∑ n ∈ (bigPrimeDivsFour k p).filter
          (fun n : ℕ => (n : ZMod (ordFour p)) = r), (1 : ℂ)‖ ^ 2 else 0) =
      ∑ r : ZMod (ordFour p), if IsUnit r then
        (classCountFour k p r : ℝ) ^ 2 else 0 :=
    Finset.sum_congr rfl (fun r _ => hterm r)
  rw [hsum] at hgen
  exact mul_left_cancel₀ hφne hgen

/-- Unit classes exhaust the diagonal: `∑_{r unit} n_{p,r} = ω_p`
(non-unit classes are empty since every `q ∈ big` is a unit mod `ord_p 4`). -/
theorem sum_classCountFour_eq167 {k : ℤ} {p : ℕ} [NeZero (ordFour p)] :
    (∑ r : ZMod (ordFour p), if IsUnit r then
      (classCountFour k p r : ℝ) else 0) = (omegaFour k p : ℝ) := by
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := bigPrimeDivsFour k p) (t := Finset.univ)
    (f := fun q : ℕ => (q : ZMod (ordFour p))) (by intro x _; simp)
  have hsumNat : (bigPrimeDivsFour k p).card =
      ∑ r : ZMod (ordFour p), classCountFour k p r := hcard
  have hsumReal : (omegaFour k p : ℝ) =
      ∑ r : ZMod (ordFour p), (classCountFour k p r : ℝ) := by
    unfold omegaFour
    exact_mod_cast hsumNat
  have hunit : ∀ r : ZMod (ordFour p),
      (if IsUnit r then (classCountFour k p r : ℝ) else 0) =
        (classCountFour k p r : ℝ) := by
    intro r
    by_cases hr : IsUnit r
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr]
      have hempty : (bigPrimeDivsFour k p).filter
          (fun q : ℕ => ((q : ZMod (ordFour p)) = r)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq hcast
        exact hr (hcast ▸ isUnit_cast_of_mem_bigPrimeDivsFour hq)
      unfold classCountFour
      rw [hempty]
      simp
  calc (∑ r : ZMod (ordFour p), if IsUnit r then
        (classCountFour k p r : ℝ) else 0)
      = ∑ r : ZMod (ordFour p), (classCountFour k p r : ℝ) :=
        Finset.sum_congr rfl (fun r _ => hunit r)
    _ = (omegaFour k p : ℝ) := hsumReal.symm

/-- **Class diagonal/off-diagonal split:** `pairs_p = ω_p + offClass_p`,
with `offClass_p = ∑_{r unit} (n_{p,r}² − n_{p,r}) ≥ 0`
(diagonal `n_r` from `q = q'`, off-diagonal `n_r² − n_r` from `q ≠ q'`
in the same class). -/
theorem pairsCardFour_eq_omega_add_offClass167 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) [NeZero (ordFour p)] :
    (pairsCardFour k p : ℝ) = (omegaFour k p : ℝ) + offClassFour k p := by
  have h1 := pairsCardFour_eq_sum_classCount_sq167 hp
  have h2 := sum_classCountFour_eq167 (k := k) (p := p)
  have hterm : ∀ r : ZMod (ordFour p),
      (if IsUnit r then (classCountFour k p r : ℝ) ^ 2 else 0) =
        (if IsUnit r then (classCountFour k p r : ℝ) else 0) +
          (if IsUnit r then
            (classCountFour k p r : ℝ) ^ 2 - (classCountFour k p r : ℝ)
          else 0) := by
    intro r
    by_cases hr : IsUnit r <;> simp [hr]
  have hsplit : (∑ r : ZMod (ordFour p), if IsUnit r then
        (classCountFour k p r : ℝ) ^ 2 else 0) =
      (∑ r : ZMod (ordFour p), if IsUnit r then
        (classCountFour k p r : ℝ) else 0) + offClassFour k p := by
    unfold offClassFour
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun r _ => hterm r)
  rw [h1, hsplit, h2]

/-- Off-class sum is nonnegative (each term `n² − n ≥ 0` for a natural `n`). -/
theorem offClassFour_nonneg167 {k : ℤ} {p : ℕ} [NeZero (ordFour p)] :
    0 ≤ offClassFour k p := by
  unfold offClassFour
  refine Finset.sum_nonneg (fun r _ => ?_)
  by_cases hr : IsUnit r
  · rw [ite_eq_left hr]
    by_cases hn : classCountFour k p r = 0
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ (classCountFour k p r : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have h0 : (0 : ℝ) ≤ (classCountFour k p r : ℝ) := by positivity
      nlinarith [h1, h0, sq_nonneg ((classCountFour k p r : ℝ) - 1)]
  · rw [ite_eq_right hr]

/-- Weighted per-prime term is nonnegative for admissible `p`. -/
theorem weightedTermFour_nonneg167 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    0 ≤ ((Nat.totient (ordFour p) : ℝ) - 1) *
      charSecondMomentTermFour k p := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφ1 : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  apply mul_nonneg (by linarith)
  unfold charSecondMomentTermFour
  positivity

/-- **Good-prime diagonal lower bound (per prime):** if `φ_p ≥ 2` and
`m_p ≤ 1/2`, then `m_p/2 ≤ (φ_p−1)·SM_p` (diagonal `m_p − m_p² ≥ m_p/2`,
off-diagonal `≥ 0`, and `φ_p − 1 ≥ 1`). -/
theorem half_mainTerm_le_weightedTerm167 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k)
    (hφ : 2 ≤ Nat.totient (ordFour p))
    (hm : mainTermFour k p ≤ 1 / 2) :
    mainTermFour k p / 2 ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) * charSecondMomentTermFour k p := by
  have hmnn : 0 ≤ mainTermFour k p := mainTermFour_nonneg
  have hφR : (2 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by exact_mod_cast hφ
  have hoff : (0 : ℝ) ≤ ((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ)) /
      (Nat.totient (ordFour p) : ℝ) := by
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (omegaFour_le_pairsCardFour k p)
  have hchar : mainTermFour k p / 2 ≤ charSecondMomentTermFour k p := by
    rw [charSecondMomentTermFour_eq hp]
    have heq : (pairsCardFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ) -
        (mainTermFour k p) ^ 2 =
        mainTermFour k p - (mainTermFour k p) ^ 2 +
          ((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ)) /
            (Nat.totient (ordFour p) : ℝ) := by
      unfold mainTermFour
      ring
    rw [heq]
    have hdiag : (mainTermFour k p) ^ 2 ≤ mainTermFour k p / 2 := by
      nlinarith [hm, hmnn, mul_nonneg hmnn (show (0 : ℝ) ≤ 1 / 2 - mainTermFour k p by linarith)]
    linarith
  calc mainTermFour k p / 2 = 1 * (mainTermFour k p / 2) := (one_mul _).symm
    _ ≤ ((Nat.totient (ordFour p) : ℝ) - 1) * (mainTermFour k p / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ ((Nat.totient (ordFour p) : ℝ) - 1) * charSecondMomentTermFour k p :=
        mul_le_mul_of_nonneg_left hchar (by linarith)

/-- **Diagonal lower bound over a good subset:** if `G ⊆ admLeFour k X` and
every `p ∈ G` is good (`φ_p ≥ 2`, `m_p ≤ 1/2`), then
`(Σ_{p∈G} m_p)/2 ≤ W_X` (all weighted terms are nonnegative). -/
theorem sum_mainTerm_half_le_weighted167 {k : ℤ} {X : ℕ} {G : Finset ℕ}
    (hG : G ⊆ admLeFour k X)
    (hφ : ∀ p ∈ G, 2 ≤ Nat.totient (ordFour p))
    (hm : ∀ p ∈ G, mainTermFour k p ≤ 1 / 2) :
    (∑ p ∈ G, mainTermFour k p) / 2 ≤ weightedCharSecondMomentFour k X := by
  calc (∑ p ∈ G, mainTermFour k p) / 2
      = ∑ p ∈ G, mainTermFour k p / 2 := Finset.sum_div _ _ _
    _ ≤ ∑ p ∈ G, ((Nat.totient (ordFour p) : ℝ) - 1) *
          charSecondMomentTermFour k p :=
        Finset.sum_le_sum (fun p hpG =>
          half_mainTerm_le_weightedTerm167
            (mem_admLeFour_iff.mp (hG hpG)).2 (hφ p hpG) (hm p hpG))
    _ ≤ ∑ p ∈ admLeFour k X, ((Nat.totient (ordFour p) : ℝ) - 1) *
          charSecondMomentTermFour k p :=
        Finset.sum_le_sum_of_subset_of_nonneg hG (fun p hp _ =>
          weightedTermFour_nonneg167 (mem_admLeFour_iff.mp hp).2)
    _ = weightedCharSecondMomentFour k X := rfl

/-- `φ_p ≥ 2` for admissible `p > 5` (unconditional): `φ_p = 1` forces
`ord_p(4) ∈ {1, 2}` (`Nat.totient_eq_one_iff`), hence `p ∣ 4² − 1 = 15`. -/
theorem two_le_totient_ordFour_of_gt167 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hp5 : 5 < p) :
    2 ≤ Nat.totient (ordFour p) := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφpos : 0 < Nat.totient (ordFour p) := Nat.totient_pos.mpr hdpos
  by_contra hlt
  push Not at hlt
  have hφ1 : Nat.totient (ordFour p) = 1 := by omega
  have hord12 : ordFour p = 1 ∨ ordFour p = 2 :=
    Nat.totient_eq_one_iff.mp hφ1
  have hdvd2 : ordFour p ∣ 2 := by
    rcases hord12 with h | h <;> simp [h]
  have hpow : (4 : ZMod p) ^ 2 = 1 := by
    have h := (orderOf_dvd_iff_pow_eq_one).mp hdvd2
    exact h
  have h16 : ((16 : ℕ) : ZMod p) = 1 := by
    have hcast : ((16 : ℕ) : ZMod p) = (4 : ZMod p) ^ 2 := by push_cast; ring
    rw [hcast, hpow]
  have hmod : 16 ≡ 1 [MOD p] := by
    have h1 : ((1 : ℕ) : ZMod p) = 1 := by simp
    rw [← h1] at h16
    exact (ZMod.natCast_eq_natCast_iff 16 1 p).mp h16
  have hdvd15 : p ∣ 15 := by
    have h := (Nat.modEq_iff_dvd' (show (1 : ℕ) ≤ 16 by norm_num)).mp hmod.symm
    exact h
  have hprime : p.Prime := hp.1
  have hdvd35 : p ∣ 3 * 5 := by simpa using hdvd15
  rcases (hprime.dvd_mul.mp hdvd35) with h3 | h5
  · have heq : p = 3 := (Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp h3
    omega
  · have heq : p = 5 := (Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp h5
    omega

/-- **Scale obstruction (∀-good form):** if every admissible `p ≤ X` is
good (`φ_p ≥ 2`, `m_p ≤ 1/2`) and `mainFour k X > 0`, then the defining
inequality of `SecondMomentHypFour` fails at `X`:
`N_X · W_X > (mainFour/2)²`.  Diagonal scale (`W_X ≥ mainFour/2`, with
`mainFour ≤ N_X/2`) exceeds the required budget (`≤ mainFour/8` for `W_X`)
by a factor `4`. -/
theorem not_card_mul_weighted_le_of_forall_good167 {k : ℤ} {X : ℕ}
    (hφ : ∀ p ∈ admLeFour k X, 2 ≤ Nat.totient (ordFour p))
    (hm : ∀ p ∈ admLeFour k X, mainTermFour k p ≤ 1 / 2)
    (hmain : 0 < mainFour k X) :
    ¬ (((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X ≤
      (mainFour k X / 2) ^ 2) := by
  intro hle
  have hW : mainFour k X / 2 ≤ weightedCharSecondMomentFour k X := by
    have h := sum_mainTerm_half_le_weighted167 (k := k) (X := X)
      (G := admLeFour k X) (Finset.Subset.refl _) hφ hm
    exact h
  have hmain_le : mainFour k X ≤ ((admLeFour k X).card : ℝ) / 2 := by
    calc mainFour k X = ∑ p ∈ admLeFour k X, mainTermFour k p := rfl
      _ ≤ ∑ _p ∈ admLeFour k X, (1 / 2 : ℝ) :=
          Finset.sum_le_sum (fun p hp => hm p hp)
      _ = ((admLeFour k X).card : ℝ) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hNnn : (0 : ℝ) ≤ ((admLeFour k X).card : ℝ) := by positivity
  have h1 : ((admLeFour k X).card : ℝ) * (mainFour k X / 2) ≤
      (mainFour k X / 2) * (mainFour k X / 2) := by
    refine le_trans (mul_le_mul_of_nonneg_left hW hNnn) ?_
    exact le_trans hle (le_of_eq (by ring))
  have hcpos : (0 : ℝ) < mainFour k X / 2 := by linarith
  have hNle : ((admLeFour k X).card : ℝ) ≤ mainFour k X / 2 :=
    le_of_mul_le_mul_right h1 hcpos
  linarith

/-- **Eventual form:** if the ∀-good regime holds eventually (with
`mainFour > 0`), then `SecondMomentHypFour k` is false.  (The ∀-good
hypothesis is sufficient, not necessary; the subset lower bound
`sum_mainTerm_half_le_weighted167` localizes the diagonal term.) -/
theorem not_secondMomentHypFour_of_eventually_forall_good167 {k : ℤ}
    (hgood : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∀ p ∈ admLeFour k X, 2 ≤ Nat.totient (ordFour p) ∧
        mainTermFour k p ≤ 1 / 2) ∧ 0 < mainFour k X) :
    ¬ SecondMomentHypFour k := by
  intro hSM
  obtain ⟨X₀, hX₀⟩ := hgood
  obtain ⟨X₁, hX₁⟩ := hSM
  have hX := hX₀ (max X₀ X₁) (le_max_left _ _)
  have hφ : ∀ p ∈ admLeFour k (max X₀ X₁), 2 ≤ Nat.totient (ordFour p) :=
    fun p hp => (hX.1 p hp).1
  have hm : ∀ p ∈ admLeFour k (max X₀ X₁), mainTermFour k p ≤ 1 / 2 :=
    fun p hp => (hX.1 p hp).2
  exact not_card_mul_weighted_le_of_forall_good167 hφ hm hX.2
    (hX₁ (max X₀ X₁) (le_max_right _ _))

end ProofGen.Erdos479
