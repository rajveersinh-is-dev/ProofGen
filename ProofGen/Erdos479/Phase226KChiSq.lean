module

public import ProofGen.Erdos479.Phase225SignedAssembly
public import ProofGen.Erdos479.Phase222ChiSq
public import ProofGen.Erdos479.Phase222Shortcut
public import ProofGen.Erdos479.Phase225EqualPair

/-!
# Erdős Problem 479: Phase 226 — the `a = k` chi-square: exact centered equal-value decomposition

## Target

`KChiSqOnly225 k` (Phase 225): `∑_{ℓ∈levelRange169 X} chiSq221^{(k)}_ℓ
≤ C·X√X/(log X)⁶`, the `a = k` conjunct of the old dyadic statistic alone.
This file attacks only that conjunct.  There is no principal floor here:
for `a = 4` the exponent `j = ℓ` is forced (`S_ℓ^{(4)} = N`, Phase 223/225),
but for general `a = k` the values `z_p = powResidueVal169 p ℓ k` are only
`(2ℓ)`-th roots of unity; no single `j ≠ 0` is forced, and the diagonal is
exactly `diagChiSq222 = ((2ℓ−1)/(2ℓ))·N_ℓ` (Phase 222).

## Exact expansion (Tier A)

Write `N = N_ℓ = #(apFinset169 X ℓ (Ek' ℓ k))`,
`EP_ℓ = #{p,p' : z_p = z_{p'}}` (`equalPairs221`),
`OffEq_ℓ = #{p≠p' : z_p = z_{p'}}` (`offDiagPairs221`), and the harmonic term
`Harm_ℓ = N(N−1)/(2ℓ)` (`harm222`).  For `p,p'` in the AP finset the inner
exponent sum is the geometric orthogonality sum with `j = 0` removed
(`inner_sum_erase_eq226`):

```
∑_{j≠0} z_p^j conj(z_{p'}^j) = 2ℓ·[z_p = z_{p'}] − 1
  = 2ℓ−1  if z_p = z_{p'},   −1  otherwise,
```

because the full sum over `j < 2ℓ` is `2ℓ` resp. `0`
(`sum_pow_mul_conj_pow221`, Phase 221) and the `j = 0` term is `1`.
Summing over ordered pairs (Phase 222's `offDiagChiSq222_cast_eq` expansion,
specialised to `a = k`) gives the two exact per-level identities proved here:

```
chiSq_k,ℓ = EP_ℓ − N²/(2ℓ)                         (all pairs)
          = OffEq_ℓ − Harm_ℓ + diag_ℓ,  diag_ℓ = ((2ℓ−1)/(2ℓ))·N   (off-diag split)
```

The first line is `chiSq_k = diag_k + off_k` with `off_k = OffEq − Harm`
(`offDiag_k_eq_centered226`); the task sketch's
`∑_{p,p'}[p∼p'] − ∑_ℓ N(N−1)/(2ℓ)` mixes the two: with *all* pairs the
subtracted term is `N²/(2ℓ)` and the sum is `chiSq` itself, with
*off-diagonal* pairs it is `N(N−1)/(2ℓ)` and the sum is `off_k`.

## The centered reduction (Tier A as an implication)

The decomposition is useful only in centered form.  Define
`centeredEqK226 = OffEq − Harm` and

```
EqualValueKHyp226 k : |∑_ℓ centeredEqK226_ℓ| ≤ C·X√X/(log X)⁶  eventually.
```

Then `KChiSqOnly225 k ↔ EqualValueKHyp226 k` for `k ≠ 0`
(`kChiSqOnly225_iff_equalValueKHyp226`), with constants differing by the
proved diagonal contribution `1` (`diagSum_eventually_le222`, Phase 222).
This is the `a = k` half of Phase 222's `OffDiagChiSqHyp222` equivalence,
rewritten in collision counts.

**Honesty note (why "centered" is essential).**  The *uncentered* bound
`∑ OffEq_ℓ ≤ C·X√X/(log X)⁶` is **not** equivalent: it implies
`KChiSqOnly225` by dropping `−Harm ≤ 0` (`KChiSqOnly225_of_uncentered226`),
but the converse would require `∑ Harm_ℓ` at the same scale, and both
`∑ OffEq` and `∑ Harm` are individually of heuristic order `X²/(log X)²`
(truth gate, `research/phase224/computational/TRUTH_GATE.md` §3: for `a = 6`
at `X = 1000`, `ℓ = 3` already has `harm = 1053` against target scale
`X√X/(log X)⁶ ≈ 0.29`).  What is small is the *difference* `OffEq − Harm`,
where the `~N²/(2ℓ)` mean of the collision count cancels the harmonic term.
Any statement of the form "bound the equal-pair sum at the dyadic scale"
without the centering is false-looking at that scale; the centered form
above is the exact remaining content.

## Trivial baseline and the gap (Tier B)

With only the in-tree trivial AP bound `N_ℓ ≤ X/(2ℓ) + 1`
(`apFinset169_card_le172`), and `OffEq, EP, Harm ≤ N²` per level
(`*_le_card_sq226` below, `EP ≤ N²` being Phase 225's
`equalPairs221_le_card_sq225`):
`∑ Harm, ∑ OffEq, ∑ EP ≤ X²/2 + 3X·log X + 2√X·log X`
(`sum_harmK_le226` etc., via `∑ℓ⁻² ≤ 2`, `∑ℓ⁻¹ ≤ 3 log X`), and
`∑ chiSq_k ≤ X²/2 + 7X·log X + 2√X·log X` (`sum_chiSq_k_trivial_le226`).
The main term exceeds the target scale by exactly the factor
`√X·(log X)⁶/2` (`trivial_Xsq_half_gap226`).

Even under the *unproved* uniform AP-density upper bound
`N_ℓ ≤ C·X/(ℓ·log X)` (Siegel–Walfisz-strength PNT for APs to modulus
`2ℓ ≤ 2√X·log X`, absent from the tree — Phase 222 Shortcut audit), one gets
only `∑ Harm ≤ C²X²/(log X)²` and `∑ OffEq ≤ 2C²X²/(log X)²`
(`sum_harm_offEq_le_of_apDensity226`, conditional arithmetic): each term
separately is still `√X·(log X)⁴` times the target scale
(`heuristic_Xsq_logsq_gap226`).  No AP bound, however strong, closes the
argument; the cancellation `OffEq − Harm` in `ℓ` and in the pair sum is the
whole content, i.e. exactly `EqualValueKHyp226`.

## Why the sharp sieve (Phase 133) does not apply

`largeSieve_prim_sharp` (Phase 133) bounds
`∑_{q≤Q}∑^*_χ‖∑_{n≤N}a_nχ(n)‖²` for coefficients `a_n` independent of `q`.
Here the summand at level `ℓ` is over the `ℓ`-dependent AP finset with
values `(z_{p,ℓ,k})^j` depending jointly on `(p,ℓ)` (and, by Phase 220,
choice-sensitive under unit twists); there is no fixed-coefficient character
sum to feed the sieve.  Same obstruction as Phase 222's header.

## Tier summary

* Tier A: bridge `chiSq221 = chiSq221ML` at `a = k`; the two exact
  decompositions; the geometric inner sum; `off_k = centeredEq`;
  the iff `KChiSqOnly225 ↔ EqualValueKHyp226` (modulo the proved diagonal);
  the uncentered one-direction implication; the gap identities.
* Tier B (explicit trivial/conditional bounds): `O(X²)` summed bounds for
  `Harm`, `OffEq`, `EP`, `chiSq_k` from `N ≤ X/(2ℓ)+1`; the conditional
  `O(X²/(log X)²)` bounds under the named AP-density hypothesis.
* Open/named: `EqualValueKHyp226 k` (centered cancellation), the AP-density
  upper bound.  `KChiSqOnly225`, `SignedKummerInput225` and Erdős 479 remain
  open; no infinitude is claimed.  Computational evidence cited above is
  evidence only (truth gate §1: `a = 6` ratios `154 → 387 → 614` at
  `X ≤ 1000`, no decay visible; labelling-sensitive).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology ComplexConjugate

/-! ## 1. The `a = k` collision counts and the centered statistic -/

/-- **Off-diagonal equal pairs at `a = k` (Phase 226):**
`OffEq_ℓ = #{p≠p' ∈ AP_ℓ(Ek') : z_p = z_{p'}}` as a real, where
`z_p = powResidueVal169 p ℓ k`. -/
noncomputable def offEqK226 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (offDiagPairs221 X ℓ k (Ek' ℓ k) : ℝ)

/-- **All equal pairs at `a = k` (Phase 226):**
`EP_ℓ = #{(p,p') ∈ AP_ℓ(Ek')² : z_p = z_{p'}}` as a real. -/
noncomputable def eqPairsK226 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (equalPairs221 X ℓ k (Ek' ℓ k) : ℝ)

/-- **Harmonic term at `a = k` (Phase 226):** `N(N−1)/(2ℓ)`, Phase 222's
`harm222` on the `Ek'` finset. -/
noncomputable def harmK226 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  harm222 X ℓ k (Ek' ℓ k)

/-- **Centered equal-value statistic at `a = k` (Phase 226):**
`OffEq_ℓ − Harm_ℓ`.  This is the off-diagonal part `offDiagChiSq222` at
`a = k` (`offDiag_k_eq_centered226`): the collision count minus its mean
`N(N−1)/(2ℓ)`.  The cancellation between the two terms is the entire
remaining content of `KChiSqOnly225` beyond the proved diagonal. -/
noncomputable def centeredEqK226 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  offEqK226 X ℓ k - harmK226 X ℓ k

/-- Phase 222's `diagContrib222` is Phase 222ChiSq's `diagChiSq222`
(both are `N(2ℓ−1)/(2ℓ)`). -/
theorem diagContrib222_eq_diagChiSq222_226 {X ℓ : ℕ} (_hℓ : 0 < ℓ) (a : ℤ)
    (E : Finset ℕ) :
    diagContrib222 X ℓ a E = diagChiSq222 X ℓ E := by
  unfold diagContrib222 diagChiSq222
  ring

/-- **Bridge (Phase 226):** at `a = k`, prime `ℓ`, `k ≠ 0`, Phase 221
DyadicCS's class-count statistic `chiSq221 powResidueVal169` (the one in
`KChiSqOnly225`) equals Phase 221 MediumL's Parseval statistic
`chiSq221ML`, via `parseval_signed221`. -/
theorem chiSq221_eq_chiSq221ML_k226 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) =
      chiSq221ML X ℓ k (Ek' ℓ k) := by
  have hz : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 :=
    fun p hp => (hzMk222 hℓp hk hp).2
  have h := parseval_signed221 hℓp.pos hz
  simp only [kummerCharSumZ220_powResidueVal169] at h
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓp.pos.ne')
  unfold chiSq221 chiSq221ML
  rw [h, ← mul_assoc, inv_mul_cancel₀ h2ℓne, one_mul]

/-! ## 2. Geometric inner sum and the exact per-level decompositions -/

/-- **Geometric inner sum at `a = k` (Phase 226):** for `p,p'` in the
`Ek'` AP finset at a prime level,
`∑_{j≠0} z_p^j·conj(z_{p'}^j) = 2ℓ·[z_p = z_{p'}] − 1` in `ℂ`: it is
`2ℓ−1` if the values agree and `−1` otherwise.  From full orthogonality
(`sum_pow_mul_conj_pow221`) minus the `j = 0` term `1`. -/
theorem inner_sum_erase_eq226 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {p p' : ℕ} (hp : p ∈ apFinset169 X ℓ (Ek' ℓ k))
    (hp' : p' ∈ apFinset169 X ℓ (Ek' ℓ k)) :
    (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
      (powResidueVal169 p ℓ k) ^ j *
        (starRingEnd ℂ) ((powResidueVal169 p' ℓ k) ^ j)) =
      if powResidueVal169 p ℓ k = powResidueVal169 p' ℓ k
        then (((2 * ℓ - 1 : ℕ)) : ℂ) else -1 := by
  have hℓpos : 0 < ℓ := hℓp.pos
  have hm : (2 * ℓ) ≠ 0 := by omega
  have hfull := sum_pow_mul_conj_pow221 hm (hzMk222 hℓp hk hp).2
    (hzMk222 hℓp hk hp').2
  have hsplit := Finset.add_sum_erase (Finset.range (2 * ℓ))
    (fun j => (powResidueVal169 p ℓ k) ^ j *
      (starRingEnd ℂ) ((powResidueVal169 p' ℓ k) ^ j))
    (Finset.mem_range.mpr (by omega : 0 < 2 * ℓ))
  have hterm0 : (powResidueVal169 p ℓ k) ^ 0 *
      (starRingEnd ℂ) ((powResidueVal169 p' ℓ k) ^ 0) = 1 := by simp
  rw [hterm0] at hsplit
  by_cases heq : powResidueVal169 p ℓ k = powResidueVal169 p' ℓ k
  · rw [ite_eq_left heq] at hfull ⊢
    rw [hfull] at hsplit
    have hcast : (((2 * ℓ - 1 : ℕ)) : ℂ) = ((2 * ℓ : ℕ) : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * ℓ)]
      push_cast
      ring
    rw [hcast]
    linear_combination hsplit
  · rw [ite_eq_right heq] at hfull ⊢
    rw [hfull] at hsplit
    linear_combination hsplit

/-- **Exact decomposition at `a = k` (Phase 226, Tier A):**
`chiSq_k,ℓ = OffEq_ℓ − Harm_ℓ + diag_ℓ`, with exact diagonal
`diag_ℓ = ((2ℓ−1)/(2ℓ))·N_ℓ` (`diagChiSq222`).  There is no principal
floor term: unlike `a = 4`, no exponent `j ≠ 0` is forced. -/
theorem chiSq_k_eq_centered_add_diag226 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) =
      centeredEqK226 X ℓ k + diagChiSq222 X ℓ (Ek' ℓ k) := by
  rw [chiSq221_eq_chiSq221ML_k226 hℓp hk,
    chiSq221ML_eq222 hℓp.pos (fun p hp => hzMk222 hℓp hk hp)]
  unfold centeredEqK226 offEqK226 harmK226
  rw [diagContrib222_eq_diagChiSq222_226 hℓp.pos]

/-- **All-pairs form at `a = k` (Phase 226, Tier A):**
`chiSq_k,ℓ = EP_ℓ − N²/(2ℓ)` — the variance of the class counts over
`μ_{2ℓ}`, with `EP_ℓ` the total equal-pair count. -/
theorem chiSq_k_eq_eqPairs_sub226 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) =
      eqPairsK226 X ℓ k -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) := by
  rw [chiSq221_eq_chiSq221ML_k226 hℓp hk,
    chiSq_eq221 hℓp.pos (fun p hp => hzMk222 hℓp hk hp)]
  unfold eqPairsK226
  rfl

/-- **The off-diagonal part at `a = k` is the centered collision count
(Phase 226):** `offDiagChiSq222^{(k)} = OffEq − Harm`.  In particular the
off-diagonal part can be negative (compare `a = 4`, where it has the
structural floor of Phase 225 §1); there is no `j = ℓ` principal stratum
for `a = k`. -/
theorem offDiag_k_eq_centered226 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k) =
      centeredEqK226 X ℓ k := by
  unfold offDiagChiSq222
  rw [chiSq_k_eq_centered_add_diag226 hℓp hk]
  ring

/-- The centered statistic is at most the uncentered off-diagonal count
(`Harm ≥ 0`, `harm222_nonneg222`). -/
theorem centeredEqK226_le_offEq226 (X ℓ : ℕ) (k : ℤ) :
    centeredEqK226 X ℓ k ≤ offEqK226 X ℓ k := by
  unfold centeredEqK226 harmK226
  have h := harm222_nonneg222 X ℓ k (Ek' ℓ k)
  linarith

/-- `EP_ℓ = N_ℓ + OffEq_ℓ` at `a = k`, in reals (from
`equalPairs221_eq`, Phase 221 MediumL). -/
theorem eqPairsK226_eq_card_add_offEq226 (X ℓ : ℕ) (k : ℤ) :
    eqPairsK226 X ℓ k =
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) + offEqK226 X ℓ k := by
  unfold eqPairsK226 offEqK226
  exact_mod_cast equalPairs221_eq (X := X) (ℓ := ℓ) (a := k) (E := Ek' ℓ k)

/-! ## 3. Summed decomposition over the level range -/

/-- **Summed decomposition at `a = k` (Phase 226):**
`∑_ℓ chiSq_k,ℓ = ∑_ℓ centeredEqK226_ℓ + ∑_ℓ diag_ℓ` over
`levelRange169 X`. -/
theorem sum_chiSq_k_eq_centered_add_diag226 {X : ℕ} {k : ℤ} (hk : k ≠ 0) :
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) =
      (∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k) +
        ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) := by
  calc (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
      = ∑ ℓ ∈ levelRange169 X,
          (centeredEqK226 X ℓ k + diagChiSq222 X ℓ (Ek' ℓ k)) := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        exact chiSq_k_eq_centered_add_diag226 (mem_levelRange169.mp hℓ).2.2.1 hk
    _ = (∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k) +
          ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) :=
        Finset.sum_add_distrib

/-- The summed centered statistic is `∑ OffEq − ∑ Harm`. -/
theorem sum_centeredEqK226_eq226 {X : ℕ} {k : ℤ} :
    (∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k) =
      (∑ ℓ ∈ levelRange169 X, offEqK226 X ℓ k) -
        ∑ ℓ ∈ levelRange169 X, harmK226 X ℓ k := by
  unfold centeredEqK226
  exact Finset.sum_sub_distrib _ _

/-- The summed off-diagonal part at `a = k` is the summed centered
statistic (Phase 222's `offDiagChiSq222` at `a = k`). -/
theorem sum_offDiag_k_eq_centered226 {X : ℕ} {k : ℤ} (hk : k ≠ 0) :
    (∑ ℓ ∈ levelRange169 X,
        offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k)) =
      ∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k := by
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  exact offDiag_k_eq_centered226 (mem_levelRange169.mp hℓ).2.2.1 hk

/-! ## 4. The centered equal-value hypothesis and the reduction -/

/-- **Centered equal-value hypothesis at `a = k` (Phase 226; open/named):**
`|∑_{ℓ∈levelRange169 X} (OffEq_ℓ − Harm_ℓ)| ≤ C·X√X/(log X)⁶` eventually.
The centering by `Harm_ℓ = N(N−1)/(2ℓ)` is essential: the uncentered sum
`∑ OffEq_ℓ` is of order `X²/(log X)²` heuristically (truth gate §3), far
above this scale; only the difference cancels. -/
def EqualValueKHyp226 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k| ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Reduction (Phase 226, Tier A as an implication):**
`EqualValueKHyp226 k → KChiSqOnly225 k` (`k ≠ 0`), constant `C+1`: the
`+1` is the proved diagonal (`diagSum_eventually_le222` at `Ek'`). -/
theorem KChiSqOnly225_of_equalValueKHyp226 {k : ℤ} (hk : k ≠ 0)
    (h : EqualValueKHyp226 k) : KChiSqOnly225 k := by
  obtain ⟨C, hC, X₀eq, heq⟩ := h
  obtain ⟨X₀diag, hdiag⟩ := diagSum_eventually_le222 k
  refine ⟨C + 1, by linarith, max X₀eq X₀diag, fun X hX => ?_⟩
  have heqX := heq X ((le_max_left X₀eq X₀diag).trans hX)
  have hdiagX := (hdiag X ((le_max_right X₀eq X₀diag).trans hX)).2
  have hsum := sum_chiSq_k_eq_centered_add_diag226 (X := X) hk
  have hcent : (∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k) ≤
      |∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k| := le_abs_self _
  have hring : (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 =
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 +
        (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
  rw [hring]
  linarith [hsum, hcent, heqX, hdiagX]

/-- **Converse reduction (Phase 226, Tier A as an implication):**
`KChiSqOnly225 k → EqualValueKHyp226 k` (`k ≠ 0`), constant `C+1`:
`|∑ centered| = |∑ chiSq − ∑ diag| ≤ ∑ chiSq + ∑ diag` (both sums
nonnegative), bounded by the hypothesis plus the proved diagonal. -/
theorem EqualValueKHyp226_of_KChiSqOnly225 {k : ℤ} (hk : k ≠ 0)
    (h : KChiSqOnly225 k) : EqualValueKHyp226 k := by
  obtain ⟨C, hC, X₀chi, hchi⟩ := h
  obtain ⟨X₀diag, hdiag⟩ := diagSum_eventually_le222 k
  refine ⟨C + 1, by linarith, max X₀chi X₀diag, fun X hX => ?_⟩
  have hchiX := hchi X ((le_max_left X₀chi X₀diag).trans hX)
  have hdiagX := (hdiag X ((le_max_right X₀chi X₀diag).trans hX)).2
  have hsum := sum_chiSq_k_eq_centered_add_diag226 (X := X) hk
  have hchinn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
      chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _
  have hdiagnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
      diagChiSq222 X ℓ (Ek' ℓ k) :=
    Finset.sum_nonneg fun ℓ hℓ =>
      diagChiSq222_nonneg (by
        have := (mem_levelRange169.mp hℓ).1
        omega) _
  have hcent_eq : (∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k) =
      (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) -
        ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) := by
    linarith [hsum]
  have hring : (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 =
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 +
        (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
  rw [hring]
  calc |∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k|
      = |(∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) -
          ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)| := by
        rw [hcent_eq]
    _ ≤ |∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)| +
          |∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)| :=
        abs_sub _ _
    _ = (∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) +
          ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) := by
        rw [abs_of_nonneg hchinn, abs_of_nonneg hdiagnn]
    _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 +
          (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 :=
        add_le_add hchiX hdiagX

/-- **Main reduction (Phase 226, Tier A):** `KChiSqOnly225 k` is
equivalent to the centered equal-value hypothesis `EqualValueKHyp226 k`
(for `k ≠ 0`), modulo the proved diagonal.  The content beyond the
diagonal is exactly the cancellation `OffEq − Harm` summed over `ℓ`. -/
theorem kChiSqOnly225_iff_equalValueKHyp226 {k : ℤ} (hk : k ≠ 0) :
    KChiSqOnly225 k ↔ EqualValueKHyp226 k :=
  ⟨EqualValueKHyp226_of_KChiSqOnly225 hk, KChiSqOnly225_of_equalValueKHyp226 hk⟩

/-- **Uncentered equal-value bound (Phase 226; named):** the off-diagonal
collision count alone is `≤ C·X√X/(log X)⁶` eventually.  Recorded only to
mark the one direction that holds: it implies `KChiSqOnly225` by dropping
`−Harm ≤ 0`, but it is **not** equivalent to it — heuristically
`∑ OffEq` is of order `X²/(log X)²` (truth gate §3), so this named bound
at the dyadic scale is implausible; see the file header. -/
def UncenteredEqK226Hyp (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, offEqK226 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Uncentered bound implies the chi-square bound (Phase 226):** drop
the nonnegative harmonic term (`centeredEqK226_le_offEq226`) and add the
proved diagonal.  No converse is claimed. -/
theorem KChiSqOnly225_of_uncentered226 {k : ℤ} (hk : k ≠ 0)
    (h : UncenteredEqK226Hyp k) : KChiSqOnly225 k := by
  obtain ⟨C, hC, X₀unc, hunc⟩ := h
  obtain ⟨X₀diag, hdiag⟩ := diagSum_eventually_le222 k
  refine ⟨C + 1, by linarith, max X₀unc X₀diag, fun X hX => ?_⟩
  have huncX := hunc X ((le_max_left X₀unc X₀diag).trans hX)
  have hdiagX := (hdiag X ((le_max_right X₀unc X₀diag).trans hX)).2
  have hsum := sum_chiSq_k_eq_centered_add_diag226 (X := X) hk
  have hcentle : (∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k) ≤
      ∑ ℓ ∈ levelRange169 X, offEqK226 X ℓ k :=
    Finset.sum_le_sum fun ℓ _ => centeredEqK226_le_offEq226 X ℓ k
  have hring : (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 =
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 +
        (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
  rw [hring]
  linarith [hsum, hcentle, huncX, hdiagX]

/-! ## 5. Trivial per-level bounds `≤ N²` and the summed `O(X²)` baseline -/

/-- **Trivial bound (Phase 226):** `EP_ℓ ≤ N_ℓ²` at `a = k` (equal pairs
are a subset of all ordered pairs; `equalPairs221_le_card_sq225`). -/
theorem eqPairsK226_le_card_sq226 (X ℓ : ℕ) (k : ℤ) :
    eqPairsK226 X ℓ k ≤ ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2 := by
  have h := equalPairs221_le_card_sq225 (X := X) (ℓ := ℓ) (a := k)
    (E := Ek' ℓ k)
  unfold eqPairsK226
  exact_mod_cast h

/-- **Trivial bound (Phase 226):** `OffEq_ℓ ≤ N_ℓ²` at `a = k`, since
`OffEq ≤ EP ≤ N²`. -/
theorem offEqK226_le_card_sq226 (X ℓ : ℕ) (k : ℤ) :
    offEqK226 X ℓ k ≤ ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2 := by
  have hEP := eqPairsK226_le_card_sq226 X ℓ k
  have hsplit := eqPairsK226_eq_card_add_offEq226 X ℓ k
  have hNnn : (0 : ℝ) ≤ ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- **Trivial bound (Phase 226):** `Harm_ℓ ≤ N_ℓ²` for `ℓ ≥ 1`, since
`N(N−1)/(2ℓ) ≤ N(N−1) ≤ N²` (the first step drops the denominator `2ℓ ≥ 1`;
`div_le_self222`). -/
theorem harmK226_le_card_sq226 {X ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℤ) :
    harmK226 X ℓ k ≤ ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2 := by
  set N : ℝ := ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) with hNdef
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hnum : N * (N - 1) ≤ N ^ 2 := by nlinarith [hNnn]
  have hℓ1 : (1 : ℝ) ≤ 2 * (ℓ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  unfold harmK226 harm222
  calc N * (N - 1) / (2 * (ℓ : ℝ)) ≤ N * (N - 1) :=
        div_le_self222 (natCast_mul_sub_one_nonneg222 _) hℓ1
    _ ≤ N ^ 2 := hnum

/-! ## 6. Summed trivial bounds from `N ≤ X/(2ℓ)+1`, and the gap -/

/-- **Summed `N²` bound (Phase 226, Tier B):** `∑_ℓ N_ℓ² ≤ X²/2 + 3X·log X
+ 2√X·log X` for `X ≥ 16`, from the trivial AP bound `N_ℓ ≤ X/(2ℓ)+1`
(`apFinset169_card_le172`), `∑ℓ⁻² ≤ 2` (`sum_inv_sq_levelRange222`),
`∑ℓ⁻¹ ≤ 3·log X` (`sum_inv_levelRange222`) and `#levels ≤ 2√X·log X`
(`card_levelRange169_le`).  Same calc as Phase 222's
`sum_abs_offDiag222_le`. -/
theorem sum_apCardK_sq_le226 {X : ℕ} (hX16 : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X,
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2) ≤
      (X : ℝ) ^ 2 / 2 + 3 * (X : ℝ) * Real.log (X : ℝ) +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hterm : ∀ ℓ ∈ levelRange169 X,
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2 ≤
        (X : ℝ) ^ 2 / 4 * ((ℓ : ℝ)⁻¹) ^ 2 + (X : ℝ) * (ℓ : ℝ)⁻¹ + 1 := by
    intro ℓ hℓ
    have hℓ0 : 0 < ℓ := by
      have := (mem_levelRange169.mp hℓ).1
      omega
    have hN : ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ≤
        (X : ℝ) / (2 * (ℓ : ℝ)) + 1 :=
      apFinset169_card_le172 hℓ0 _
    have h4 : ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) ^ 2 =
        (X : ℝ) ^ 2 / 4 * ((ℓ : ℝ)⁻¹) ^ 2 + (X : ℝ) * (ℓ : ℝ)⁻¹ + 1 := by
      have hℓRne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    calc ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2
        ≤ ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
      _ = (X : ℝ) ^ 2 / 4 * ((ℓ : ℝ)⁻¹) ^ 2 + (X : ℝ) * (ℓ : ℝ)⁻¹ + 1 := h4
  calc (∑ ℓ ∈ levelRange169 X,
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2)
      ≤ ∑ ℓ ∈ levelRange169 X,
          ((X : ℝ) ^ 2 / 4 * ((ℓ : ℝ)⁻¹) ^ 2 + (X : ℝ) * (ℓ : ℝ)⁻¹ + 1) :=
        Finset.sum_le_sum hterm
    _ = ((X : ℝ) ^ 2 / 4) * (∑ ℓ ∈ levelRange169 X, ((ℓ : ℝ)⁻¹) ^ 2) +
          (X : ℝ) * (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)⁻¹) +
            ((levelRange169 X).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((X : ℝ) ^ 2 / 4) * 2 + (X : ℝ) * (3 * Real.log (X : ℝ)) +
          2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (sum_inv_sq_levelRange222 hX16)
            (by positivity))
          (mul_le_mul_of_nonneg_left (sum_inv_levelRange222 hX16)
            (Nat.cast_nonneg X)))
          (card_levelRange169_le X hX16)
    _ = (X : ℝ) ^ 2 / 2 + 3 * (X : ℝ) * Real.log (X : ℝ) +
          2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring

/-- **Trivial summed harmonic bound (Phase 226, Tier B):**
`∑_ℓ Harm_ℓ ≤ X²/2 + 3X·log X + 2√X·log X` for `X ≥ 16`, from
`Harm_ℓ ≤ N_ℓ²` (`harmK226_le_card_sq226`).  The `X²/2` main term is
`O(X²)`, not `O(X²/(log X)²)`: the trivial AP bound loses the `1/log X`
AP density at every level. -/
theorem sum_harmK_le226 {X : ℕ} (hX16 : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, harmK226 X ℓ k) ≤
      (X : ℝ) ^ 2 / 2 + 3 * (X : ℝ) * Real.log (X : ℝ) +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  refine le_trans ?_ (sum_apCardK_sq_le226 hX16 k)
  apply Finset.sum_le_sum
  intro ℓ hℓ
  have hℓ0 : 0 < ℓ := by
    have := (mem_levelRange169.mp hℓ).1
    omega
  exact harmK226_le_card_sq226 hℓ0 k

/-- **Trivial summed equal-pair bound (Phase 226, Tier B):**
`∑_ℓ OffEq_ℓ ≤ X²/2 + 3X·log X + 2√X·log X` for `X ≥ 16`, from
`OffEq_ℓ ≤ N_ℓ²`.  This is the uncentered collision sum at its trivial
scale; it does not approach the dyadic scale (see the gap below). -/
theorem sum_offEqK_le226 {X : ℕ} (hX16 : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, offEqK226 X ℓ k) ≤
      (X : ℝ) ^ 2 / 2 + 3 * (X : ℝ) * Real.log (X : ℝ) +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  refine le_trans ?_ (sum_apCardK_sq_le226 hX16 k)
  apply Finset.sum_le_sum
  intro ℓ _
  exact offEqK226_le_card_sq226 X ℓ k

/-- **Trivial summed all-pairs bound (Phase 226, Tier B):**
`∑_ℓ EP_ℓ ≤ X²/2 + 3X·log X + 2√X·log X` for `X ≥ 16`. -/
theorem sum_eqPairsK_le226 {X : ℕ} (hX16 : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, eqPairsK226 X ℓ k) ≤
      (X : ℝ) ^ 2 / 2 + 3 * (X : ℝ) * Real.log (X : ℝ) +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  refine le_trans ?_ (sum_apCardK_sq_le226 hX16 k)
  apply Finset.sum_le_sum
  intro ℓ _
  exact eqPairsK226_le_card_sq226 X ℓ k

/-- **Trivial summed chi-square bound at `a = k` (Phase 226, Tier B):**
`∑_ℓ chiSq_k,ℓ ≤ X²/2 + 7X·log X + 2√X·log X` for `X ≥ 16`, `k ≠ 0`:
`chiSq = OffEq − Harm + diag ≤ OffEq + diag`, summing the trivial
`OffEq` bound above with the Phase 222 diagonal bound `4X·log X`
(`sum_diagChiSq222_le`).  This is the best bound on the `a = k` statistic
available without either the centered cancellation
(`EqualValueKHyp226`) or a uniform AP-density upper bound; its main term
exceeds the target scale by `√X·(log X)⁶/2` (`trivial_Xsq_half_gap226`). -/
theorem sum_chiSq_k_trivial_le226 {X : ℕ} (hX16 : 16 ≤ X) {k : ℤ}
    (hk : k ≠ 0) :
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      (X : ℝ) ^ 2 / 2 + 7 * (X : ℝ) * Real.log (X : ℝ) +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  calc (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
      = (∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k) +
          ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) :=
        sum_chiSq_k_eq_centered_add_diag226 hk
    _ ≤ (∑ ℓ ∈ levelRange169 X, offEqK226 X ℓ k) +
          ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) :=
        add_le_add
          (Finset.sum_le_sum fun ℓ _ => centeredEqK226_le_offEq226 X ℓ k)
          le_rfl
    _ ≤ ((X : ℝ) ^ 2 / 2 + 3 * (X : ℝ) * Real.log (X : ℝ) +
            2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) +
          4 * (X : ℝ) * Real.log (X : ℝ) :=
        add_le_add (sum_offEqK_le226 hX16 k)
          (sum_diagChiSq222_le hX16 (fun ℓ => Ek' ℓ k))
    _ = (X : ℝ) ^ 2 / 2 + 7 * (X : ℝ) * Real.log (X : ℝ) +
          2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring

/-- **Trivial-bound gap (Phase 226):** the trivial main term `X²/2` is
`(√X·(log X)⁶/2)` times the target scale `X√X/(log X)⁶` — the trivial AP
bound loses exactly this factor, so `sum_chiSq_k_trivial_le226` cannot
close `KChiSqOnly225`. -/
theorem trivial_Xsq_half_gap226 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) ^ 2 / 2 =
      ((Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 6) / 2) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
  have hs : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have e1 : ((Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 6) / 2) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) =
      (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
        (Real.log (X : ℝ)) ^ 6 / (2 * (Real.log (X : ℝ)) ^ 6) := by ring
  rw [e1, hs]
  field_simp

/-- **Heuristic-scale gap (Phase 226):** even the density scale
`X²/(log X)²` (the order of `∑ Harm` and `∑ OffEq` separately under the
heuristic `N_ℓ ≍ X/(ℓ·log X)`, `[p∼p'] ≍ 1/(2ℓ)`) is
`√X·(log X)⁴` times the target scale `X√X/(log X)⁶`.  Hence no bound on
either centered term separately — at any strength of AP upper bound —
reaches the dyadic scale; only their difference can. -/
theorem heuristic_Xsq_logsq_gap226 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 =
      (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
  have hs : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have e1 : (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) =
      (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
        (Real.log (X : ℝ)) ^ 4 / (Real.log (X : ℝ)) ^ 6 := by ring
  rw [e1, hs]
  field_simp

/-! ## 7. Conditional density bound: what a uniform AP upper bound would buy -/

/-- **Conditional density bounds (Phase 226, Tier B conditional):** under
the *unproved* uniform AP-density upper bound
`N_ℓ ≤ C·X/(ℓ·log X)` for all `ℓ ∈ levelRange169 X` (Siegel–Walfisz-strength
PNT in APs to modulus `2ℓ`, absent from the tree), the two centered terms
separately satisfy
`∑ Harm_ℓ ≤ C²·X²/(log X)²` and `∑ OffEq_ℓ ≤ 2C²·X²/(log X)²` for
`X ≥ 16`.  Per level: `Harm_ℓ ≤ N²/(2ℓ) ≤ (C²X²/(2(log X)²))·ℓ⁻³` and
`OffEq_ℓ ≤ N² ≤ (C²X²/(log X)²)·ℓ⁻²`; summing uses `ℓ⁻³ ≤ ℓ⁻²` (`ℓ ≥ 1`)
and `∑ℓ⁻² ≤ 2` (`sum_inv_sq_levelRange222`).  Even this buys only the
`X²/(log X)²` scale for each term — `√X·(log X)⁴` above the target
(`heuristic_Xsq_logsq_gap226`) — confirming that the density bound is not
the missing input; the centered cancellation is. -/
theorem sum_harm_offEq_le_of_apDensity226 {X : ℕ} (hX16 : 16 ≤ X) {k : ℤ}
    {C : ℝ} (_hC : 0 ≤ C)
    (hdens : ∀ ℓ ∈ levelRange169 X,
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ≤
        C * (X : ℝ) / ((ℓ : ℝ) * Real.log (X : ℝ))) :
    (∑ ℓ ∈ levelRange169 X, harmK226 X ℓ k) ≤
        C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 ∧
      (∑ ℓ ∈ levelRange169 X, offEqK226 X ℓ k) ≤
        2 * C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hLne : Real.log (X : ℝ) ≠ 0 := hlogpos.ne'
  -- `N_ℓ² ≤ (C²X²/(log X)²)·ℓ⁻²` at every level in the range.
  have hNsq : ∀ ℓ ∈ levelRange169 X,
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2 ≤
        (C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * ((ℓ : ℝ)⁻¹) ^ 2 := by
    intro ℓ hℓ
    have hℓRne : (ℓ : ℝ) ≠ 0 := by
      have h3 := (mem_levelRange169.mp hℓ).1
      exact Nat.cast_ne_zero.mpr (by omega)
    have hle := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdens ℓ hℓ) 2
    have heq : (C * (X : ℝ) / ((ℓ : ℝ) * Real.log (X : ℝ))) ^ 2 =
        (C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * ((ℓ : ℝ)⁻¹) ^ 2 := by
      field_simp
    rwa [heq] at hle
  -- `Harm_ℓ ≤ (C²X²/(2(log X)²))·ℓ⁻³` at every level in the range.
  have hharm : ∀ ℓ ∈ levelRange169 X, harmK226 X ℓ k ≤
      (C ^ 2 * (X : ℝ) ^ 2 / (2 * (Real.log (X : ℝ)) ^ 2)) * ((ℓ : ℝ)⁻¹) ^ 3 := by
    intro ℓ hℓ
    have hℓ0 : 0 < ℓ := by
      have := (mem_levelRange169.mp hℓ).1
      omega
    have hℓRne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set N : ℝ := ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) with hNdef
    have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hnum : N * (N - 1) ≤ N ^ 2 := by nlinarith [hNnn]
    have h1 : harmK226 X ℓ k ≤ N ^ 2 / (2 * (ℓ : ℝ)) := by
      unfold harmK226 harm222
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have h2 : N ^ 2 / (2 * (ℓ : ℝ)) ≤
        ((C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * ((ℓ : ℝ)⁻¹) ^ 2) /
          (2 * (ℓ : ℝ)) :=
      div_le_div_of_nonneg_right (hNsq ℓ hℓ) (by positivity)
    have heq : ((C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * ((ℓ : ℝ)⁻¹) ^ 2) /
          (2 * (ℓ : ℝ)) =
        (C ^ 2 * (X : ℝ) ^ 2 / (2 * (Real.log (X : ℝ)) ^ 2)) * ((ℓ : ℝ)⁻¹) ^ 3 := by
      field_simp
    exact h1.trans (h2.trans_eq heq)
  -- `ℓ⁻³ ≤ ℓ⁻²` for `ℓ ≥ 1`.
  have hcube : ∀ ℓ ∈ levelRange169 X, ((ℓ : ℝ)⁻¹) ^ 3 ≤ ((ℓ : ℝ)⁻¹) ^ 2 := by
    intro ℓ hℓ
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by
      have h3 := (mem_levelRange169.mp hℓ).1
      exact_mod_cast (by omega : 1 ≤ ℓ)
    have hinvnn : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := by positivity
    have hinvle : (ℓ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ1
    calc ((ℓ : ℝ)⁻¹) ^ 3 = ((ℓ : ℝ)⁻¹) ^ 2 * (ℓ : ℝ)⁻¹ := by ring
      _ ≤ ((ℓ : ℝ)⁻¹) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hinvle (pow_nonneg hinvnn 2)
      _ = ((ℓ : ℝ)⁻¹) ^ 2 := mul_one _
  have hfac1nn : (0 : ℝ) ≤
      C ^ 2 * (X : ℝ) ^ 2 / (2 * (Real.log (X : ℝ)) ^ 2) := by positivity
  have hfac2nn : (0 : ℝ) ≤ C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
    positivity
  have hharmSum : (∑ ℓ ∈ levelRange169 X, harmK226 X ℓ k) ≤
      C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
    calc (∑ ℓ ∈ levelRange169 X, harmK226 X ℓ k)
        ≤ ∑ ℓ ∈ levelRange169 X,
            (C ^ 2 * (X : ℝ) ^ 2 / (2 * (Real.log (X : ℝ)) ^ 2)) *
              ((ℓ : ℝ)⁻¹) ^ 3 :=
          Finset.sum_le_sum hharm
      _ = (C ^ 2 * (X : ℝ) ^ 2 / (2 * (Real.log (X : ℝ)) ^ 2)) *
            ∑ ℓ ∈ levelRange169 X, ((ℓ : ℝ)⁻¹) ^ 3 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C ^ 2 * (X : ℝ) ^ 2 / (2 * (Real.log (X : ℝ)) ^ 2)) *
            ∑ ℓ ∈ levelRange169 X, ((ℓ : ℝ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcube) hfac1nn
      _ ≤ (C ^ 2 * (X : ℝ) ^ 2 / (2 * (Real.log (X : ℝ)) ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_levelRange222 hX16) hfac1nn
      _ = C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
          field_simp
  have hoffSum : (∑ ℓ ∈ levelRange169 X, offEqK226 X ℓ k) ≤
      2 * C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
    have hoff : ∀ ℓ ∈ levelRange169 X, offEqK226 X ℓ k ≤
        (C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * ((ℓ : ℝ)⁻¹) ^ 2 :=
      fun ℓ hℓ => (offEqK226_le_card_sq226 X ℓ k).trans (hNsq ℓ hℓ)
    calc (∑ ℓ ∈ levelRange169 X, offEqK226 X ℓ k)
        ≤ ∑ ℓ ∈ levelRange169 X,
            (C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * ((ℓ : ℝ)⁻¹) ^ 2 :=
          Finset.sum_le_sum hoff
      _ = (C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) *
            ∑ ℓ ∈ levelRange169 X, ((ℓ : ℝ)⁻¹) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_levelRange222 hX16) hfac2nn
      _ = 2 * C ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by ring
  exact ⟨hharmSum, hoffSum⟩

end ProofGen.Erdos479
